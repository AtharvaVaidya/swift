//===--- ForkShared.h - State shared by forked frontend workers -*- C++ -*-===//
#ifndef SWIFT_BASIC_FORKSHARED_H
#define SWIFT_BASIC_FORKSHARED_H

#include "llvm/ADT/StringRef.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace swift {
namespace fork_shared {

/// Edit-loop reuse: nothing outside function bodies changed in the primary
/// file, so the running image's metadata for its types is still right and
/// IRGen need not emit it again.
extern bool ReuseLocalTypes;
/// Set while the warm daemon re-points a body at new text: the body's
/// "original" range (used by scope lookup) must follow it, not stay on the
/// text the daemon parsed first.
extern bool ReplaceOriginalBodyRange;
/// Warm edit: the function declarations whose bodies changed since the image
/// was built. Empty when the request isn't a warm body-only edit.
void noteEditedBody(const void *fn);
bool isEditedBody(const void *fn);
bool haveEditedBodies();
const std::vector<const void *> &editedBodies();
/// SILGen and IRGen work only on the edited bodies (and what they need)
/// instead of the whole file. Off with SWIFT_REUSE_SILGEN_FILE=1.
bool editedOnly();
/// Warm daemon: a SIL module for the primary file, made before forking, that
/// already holds what lowering the file deserialized from other modules.
/// Taken (owned) by the first lowering that uses it.
extern void *ParkedSILModule;
/// This lowering took the parked module: what it deserialized is linked.
extern bool UsingParkedSILModule;
/// Warm daemon: remember serialized-linkage lookups for the forked requests.
extern bool CacheLinkageLookups;
/// A remembered lookup of \p name asked with linkage \p before, if any.
bool knownLinkage(llvm::StringRef name, uint8_t before, uint8_t &after);
void rememberLinkage(llvm::StringRef name, uint8_t before, uint8_t after);
/// Lookups made since the fork, one "name before after" line each.
const std::string &newLinkageLines();
/// Read lines written by newLinkageLines() into the remembered lookups.
void rememberLinkageLines(llvm::StringRef lines);


/// When non-null, a table in memory shared by all workers forked from one
/// frontend. Each module-local helper function (outlined copies, etc.) is
/// defined by the first worker that needs it; the others only declare it.
extern std::atomic<uint64_t> *HelperTable;
extern size_t HelperTableSlots;

/// Allocate the shared table (call before forking).
void createHelperTable(size_t slots);

/// Returns true if the calling worker should define helper \p name.
bool claimHelper(llvm::StringRef name);

/// SWIFT_PART_FILES=<list file>: this frontend builds one part of a module's
/// interface. Only the listed files are type-checked and serialized.
bool inPart(llvm::StringRef filename);

/// Replace the part file list (a forked emitter building one part).
void setPartFiles(const char *listPath);

/// The primaries of the job a forked worker came from; treating them as primary
/// keeps output independent of how files were split among workers.
void setForkJobPrimaries(const std::vector<std::string> &filenames);
bool wasForkJobPrimary(llvm::StringRef filename);

/// SWIFT_PHASE_INSTR=<file>: append "<pid> <ppid> <instructions> <stage>"
/// for each stage a frontend process finishes.
void phaseMark(const char *stage);

/// With SWIFT_PHASE_INSTR, the time spent inside the outermost such scope of
/// each kind (0: Swift module deserialization, 1: Clang import, 2: function
/// body type checking) is added up
/// and reported with every phase mark.
bool phaseTimersOn();
uint64_t phaseTicks();
extern uint64_t PhaseScopeTicks[3];
extern thread_local unsigned PhaseScopeDepth[3];
template <unsigned Kind> struct PhaseScope {
  uint64_t start = 0;
  PhaseScope() {
    if (phaseTimersOn() && PhaseScopeDepth[Kind]++ == 0)
      start = phaseTicks();
  }
  ~PhaseScope() {
    if (start && --PhaseScopeDepth[Kind] == 0)
      PhaseScopeTicks[Kind] += phaseTicks() - start;
    else if (!start && phaseTimersOn())
      --PhaseScopeDepth[Kind];
  }
};
using DeserializeScope = PhaseScope<0>;
using ClangImportScope = PhaseScope<1>;
using BodyCheckScope = PhaseScope<2>;

} // namespace fork_shared
} // namespace swift

#endif
