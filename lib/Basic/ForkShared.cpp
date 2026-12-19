//===--- ForkShared.cpp - State shared by forked frontend workers ---------===//
#include "swift/Basic/ForkShared.h"
#include "llvm/Support/xxhash.h"
#include <sys/mman.h>
#include "llvm/ADT/SmallPtrSet.h"
#include "llvm/ADT/StringMap.h"
#include "llvm/ADT/StringSet.h"
#include "llvm/ADT/Twine.h"
#include "llvm/Support/MemoryBuffer.h"
#include <cstdlib>

#include <fcntl.h>
#include <libproc.h>
#include <mach/mach_time.h>
#include <unistd.h>

using namespace swift;

uint64_t fork_shared::PhaseScopeTicks[3] = {0, 0, 0};
thread_local unsigned fork_shared::PhaseScopeDepth[3] = {0, 0, 0};
bool fork_shared::phaseTimersOn() {
  static const bool on = ::getenv("SWIFT_PHASE_INSTR") != nullptr;
  return on;
}
uint64_t fork_shared::phaseTicks() { return mach_absolute_time(); }

void fork_shared::phaseMark(const char *stage) {
  static const char *path = ::getenv("SWIFT_PHASE_INSTR");
  if (!path)
    return;
  static bool registered = false;
  if (!registered) {
    registered = true;
    ::atexit([] { phaseMark("process exit"); });
  }
  struct rusage_info_v4 ru;
  if (proc_pid_rusage(getpid(), RUSAGE_INFO_V4, (rusage_info_t *)&ru) != 0)
    return;
  char line[256];
  int n = ::snprintf(line, sizeof line, "%d %d %llu %llu %llu %llu %llu %s\n",
                     (int)getpid(), (int)getppid(),
                     (unsigned long long)ru.ri_instructions,
                     (unsigned long long)mach_absolute_time(),
                     (unsigned long long)PhaseScopeTicks[0],
                     (unsigned long long)PhaseScopeTicks[1],
                     (unsigned long long)PhaseScopeTicks[2], stage);
  int fd = ::open(path, O_WRONLY | O_APPEND | O_CREAT, 0644);
  if (fd < 0)
    return;
  (void)::write(fd, line, n);
  ::close(fd);
}

std::atomic<uint64_t> *fork_shared::HelperTable = nullptr;
size_t fork_shared::HelperTableSlots = 0;
bool fork_shared::ReuseLocalTypes = false;
bool fork_shared::ReplaceOriginalBodyRange = false;
void *fork_shared::ParkedSILModule = nullptr;
bool fork_shared::UsingParkedSILModule = false;
bool fork_shared::CacheLinkageLookups = false;

static llvm::StringMap<std::pair<uint8_t, uint8_t>> linkageAnswers;
static std::string linkageLines;
bool fork_shared::knownLinkage(llvm::StringRef name, uint8_t before,
                               uint8_t &after) {
  auto found = linkageAnswers.find(name);
  if (found == linkageAnswers.end() || found->second.first != before)
    return false;
  after = found->second.second;
  return true;
}
void fork_shared::rememberLinkage(llvm::StringRef name, uint8_t before,
                                  uint8_t after) {
  linkageAnswers[name] = {before, after};
  linkageLines += (name + " " + llvm::Twine(unsigned(before)) + " " +
                   llvm::Twine(unsigned(after)) + "\n")
                      .str();
}
const std::string &fork_shared::newLinkageLines() { return linkageLines; }
void fork_shared::rememberLinkageLines(llvm::StringRef lines) {
  while (!lines.empty()) {
    auto [line, rest] = lines.split('\n');
    lines = rest;
    auto [name, nums] = line.split(' ');
    auto [b, a] = nums.split(' ');
    unsigned before, after;
    if (!name.empty() && !b.getAsInteger(10, before) &&
        !a.getAsInteger(10, after))
      linkageAnswers[name] = {uint8_t(before), uint8_t(after)};
  }
}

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

static llvm::StringSet<> *readPartFiles(const char *path) {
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
}
static llvm::StringSet<> *PartFiles = readPartFiles(::getenv("SWIFT_PART_FILES"));

static llvm::StringSet<> *ForkJobPrimaries = nullptr;

void fork_shared::setForkJobPrimaries(const std::vector<std::string> &filenames) {
  ForkJobPrimaries = new llvm::StringSet<>();
  for (auto &f : filenames)
    ForkJobPrimaries->insert(f);
}

bool fork_shared::wasForkJobPrimary(llvm::StringRef filename) {
  return ForkJobPrimaries && ForkJobPrimaries->contains(filename);
}

void fork_shared::setPartFiles(const char *listPath) {
  PartFiles = readPartFiles(listPath);
}

bool fork_shared::inPart(llvm::StringRef filename) {
  return !PartFiles || PartFiles->contains(filename);
}
