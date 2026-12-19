//===--- ForkShared.cpp - State shared by forked frontend workers ---------===//
#include "swift/Basic/ForkShared.h"
#include "llvm/Support/xxhash.h"
#include <sys/mman.h>
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/Support/MemoryBuffer.h"
#include <cstdlib>

using namespace swift;

std::atomic<uint64_t> *fork_shared::HelperTable = nullptr;
size_t fork_shared::HelperTableSlots = 0;
bool fork_shared::ReuseLocalTypes = false;
bool fork_shared::ReplaceOriginalBodyRange = false;

static llvm::SmallPtrSet<const void *, 8> editedBodySet;
static std::vector<const void *> editedBodyList;
static bool editedBodiesKnown = false;
void fork_shared::noteEditedBody(const void *fn) {
  if (editedBodySet.insert(fn).second)
    editedBodyList.push_back(fn);
  editedBodiesKnown = true;
}
bool fork_shared::isEditedBody(const void *fn) { return editedBodySet.count(fn); }
bool fork_shared::haveEditedBodies() { return editedBodiesKnown; }
const std::vector<const void *> &fork_shared::editedBodies() {
  return editedBodyList;
}
bool fork_shared::editedOnly() {
  static const bool off = ::getenv("SWIFT_REUSE_SILGEN_FILE") != nullptr;
  return editedBodiesKnown && ReuseLocalTypes && !off;
}

void fork_shared::createHelperTable(size_t slots) {
  void *mem = ::mmap(nullptr, slots * sizeof(uint64_t), PROT_READ | PROT_WRITE,
                     MAP_SHARED | MAP_ANON, -1, 0);
  if (mem == MAP_FAILED)
    return;
  HelperTable = static_cast<std::atomic<uint64_t> *>(mem);
  HelperTableSlots = slots;
}

bool fork_shared::claimHelper(llvm::StringRef name) {
  if (!HelperTable)
    return true;
  uint64_t h = llvm::xxh3_64bits(name) | 1;
  size_t mask = HelperTableSlots - 1;
  for (size_t slot = h & mask, probes = 0; probes < HelperTableSlots;
       slot = (slot + 1) & mask, ++probes) {
    uint64_t cur = HelperTable[slot].load(std::memory_order_acquire);
    if (cur == h)
      return false;
    if (cur == 0) {
      if (HelperTable[slot].compare_exchange_strong(cur, h))
        return true;
      if (cur == h)
        return false;
    }
  }
  return true; // table full: define locally (still correct, just duplicated)
}

bool fork_shared::inPart(llvm::StringRef filename) {
  static llvm::StringSet<> *part = [] () -> llvm::StringSet<> * {
    const char *path = ::getenv("SWIFT_PART_FILES");
    if (!path)
      return nullptr;
    auto buf = llvm::MemoryBuffer::getFile(path);
    if (!buf)
      return nullptr;
    auto *set = new llvm::StringSet<>();
    llvm::StringRef rest = (*buf)->getBuffer();
    while (!rest.empty()) {
      auto [line, tail] = rest.split('\n');
      rest = tail;
      if (!line.trim().empty())
        set->insert(line.trim());
    }
    return set;
  }();
  return !part || part->contains(filename);
}
