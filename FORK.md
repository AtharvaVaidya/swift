# fast-frontend: a faster Swift 6.4.4 frontend

This branch is the `swift-6.4.4-RELEASE` compiler plus changes to make full and incremental builds
of large Swift projects (SwiftUI apps in particular) faster. It is maintained separately from
upstream. Every change is in the frontend (`swift-frontend`); the driver, the standard library and
the language are unchanged.

Everything the fork adds is switched on by environment variables. With none of them set, the
compiler behaves as the unmodified compiler, apart from the type-checker speedups, which are always on.

## What is proven, and what is not

- **Objects.** The type-checker speedups and stage counters are on in every build; the fork workers
  and forked module emission are on when their variables are set. Builds with these produce objects
  byte-identical to the unmodified 6.4.4 compiler, with one exception: the
  `__LLVM,__swift_modhash` section can differ when the frontend binary itself differs (for example,
  a PGO build against a non-PGO build). That section is a hash of the intermediate code, used only
  to skip code generation on an unchanged rebuild. The linker drops it.
- **How this was checked.** Every output of three large modules (about 1,500 files: objects, `.d`,
  `.swiftdeps`) was compared byte for byte between two frontends at the same paths. Modules written
  by forked emission were also checked through their clients: objects compiled against them are
  byte-identical to objects compiled against the regular module.
- **Type checker.** The type checker accepts a little more than stock: a few expressions marked
  "FIXME: should work" in the upstream test suite now compile.
- **Experimental**, not covered by the above:
  - the stencil code generator (`SWIFT_BASELINE_*`);
  - the edit-loop daemon and per-function reuse (`SWIFT_WARM_*`, `SWIFT_REUSE_*`).

  Both are tested, but not proven identical. See their sections for known limits.

## What the fork changes

### Fork-after-import workers (`SWIFT_FORK_WORKERS=N`)

A batch-mode frontend job with many primary files parses all files and resolves imports once. It
then forks N worker processes, each compiling a share of the primaries. Work done once and shared:
- setup;
- SDK and Clang module loading;
- optionally, signature checking of every declaration (`SWIFT_FORK_PRECHECK`).

Each worker does its own bodies, SIL, IRGen and LLVM.

- `SWIFT_FORK_WORKERS=N`: number of workers. The driver must hand the frontend all files in one job:
  `-enable-batch-mode -j1 -driver-batch-count 1`.
- `SWIFT_FORK_PRECHECK=1|2|3`: what to check before forking.
  - 1: every declaration's signature.
  - 2: only types, stored properties and protocol requirements.
  - 3: like 1, minus private members.
- `SWIFT_FORK_COSTS=<file>`: lines of `<cost> <source path>`, used to balance workers. Files not
  listed are costed by size.
- `SWIFT_FORK_PER_FILE=1`: one child per file, at most N at a time. Useful to measure per-file costs.
- `SWIFT_FORK_TRACE=1`: per-worker timing and instruction counts on stderr.
- `SWIFT_FORK_WORKER_NICE=<n>`: scheduling priority of the workers.
- `SWIFT_FORK_SHARE_HELPERS=1`: experimental. Workers share a table so that only one of them defines
  each shared helper.

### Forked module emission

- `SWIFT_FORK_EMIT_MODULE=<path>`: the object job also forks an emitter. The emitter type-checks for
  module emission, as `-experimental-skip-non-inlinable-function-bodies-without-types` would, and
  writes the module. No separate emit-module job is needed.
- `SWIFT_FORK_EMIT_PARTS=<files>=<part>,...`: one forked emitter per interface part.
- `SWIFT_PART_FILES=<files>`: a whole-module emit-module job builds only the declarations of the
  listed files.

A module file whose first line is `SWIFTMODULEPARTS` lists part modules, one path per line, and is
loaded as their union. This lets a large module's interface be emitted in parallel.

Limit: a module written by forked emission has no cross-module incremental-information block.
Objects compiled against it are unaffected.

### Type-checker speedups (always on)

- Memoized overload types and request hashes.
- Recorded lookup results replayed instead of recomputed (`SWIFT_NO_RECORDED_LOOKUPS=1` turns this
  off; `SWIFT_VERIFY_IMPORTED_LOOKUP_CACHE` and `SWIFT_VERIFY_SEMA_CACHES` check it).
- Early rejection of overloads whose closure argument cannot match the parameter.
- Binding types that are already known before attempting a disjunction.

### Edit-loop daemon and per-function reuse (experimental)

- `SWIFT_WARM_SOCKET=<path>`: the frontend loads a module's imports once and parks. Each connection
  then runs one compile in a forked child. The request is NUL-separated: the working directory, then
  the arguments, then an empty string.
- `SWIFT_REUSE_BASELINE=<file>`: after a body-only edit, only the edited functions are type-checked,
  lowered and code-generated. The state lives in `<file>.sema`; the rest of the object is reused.
- Other switches turn individual steps off or print diagnostics: `SWIFT_WARM_NO_*`, `SWIFT_WARM_*`,
  `SWIFT_REUSE_*`.

Known limits:
- Reuse assumes the edit leaves every declaration's signature unchanged. A signature change falls
  back to a full compile of the file.
- The daemon serves one module configuration.

### Stage counters

- `SWIFT_PHASE_INSTR=<file>`: each frontend process appends one line per finished stage:
  `<pid> <ppid> <instructions> <ticks> <deser> <clang> <body> <stage>`. The last three are time
  spent deserializing Swift modules, importing Clang declarations and type-checking function bodies.
  Forked workers and emitters report too.

### Stencil code generator (experimental: `SWIFT_BASELINE_*`)

- `SWIFT_BASELINE_CACHE=<file>`: object jobs emit the functions they can from precompiled machine
  code stencils. The rest go through LLVM, and the two objects are merged.
- `SWIFT_BASELINE_GEN=1`: fill the cache from this module first.
- `SWIFT_BASELINE_LOG=<file>`: one JSON line per object, with acceptance counts and the reasons
  functions were declined.
- `SWIFT_BASELINE_TRACE=1`: says on stderr whether the stencil path ran.

Known limits:
- Functions emitted from stencils carry no debug info. Line breakpoints and stepping in them do not
  work.
- A cache belongs to one version of the generator. Rebuild it whenever `lib/IRGen/BaselineCodegen.cpp`
  changes.
- The generator takes a global lock. Forking while another thread holds it would deadlock the
  child, so don't combine it with threaded IRGen and forking.
- It is arm64 only, and object output only.
- Wrong-code bugs have been found and fixed. Treat its objects as unproven.

### Smaller changes

- `-plugin-path`: library macro plugins that sit in another toolchain run in that toolchain's own
  `swift-plugin-server`. Two copies of the host libraries can't load in one process.
  `SWIFT_INPROC_PLUGINS=1` restores the stock in-process loading.
- These two change objects on purpose and are not covered by the identity proof:
  - `SWIFT_FAST_O0=1`: a shorter LLVM pipeline for `-Onone`.
  - `SWIFT_SHARE_CONTEXT_DTORS=1`: closure contexts with the same capture layout share one
    destructor.
- `SWIFT_KEEP_PREVIEWS_IN_MODULE_EMIT=1`: by default, `#Preview` bodies are not expanded when only
  the module is emitted; this keeps them.

## Building

The usual Swift checkout layout applies (`swift/`, `llvm-project/`, `cmark/`, ... side by side; see
`utils/update-checkout`). On macOS with Xcode, build with the scripts in `utils/fast-frontend/`. They
work from any directory, and put builds in `../build/<subdir>` next to the checkout.

The scripts copy the host Xcode toolchain's version strings into the build. Prebuilt SDK modules
are then accepted, and the frontend can stand in for Xcode's (for example through
`SWIFT_DRIVER_SWIFT_FRONTEND_EXEC`). The built frontend expects the matching `lib/` directory next
to its `bin/`, as in the build tree.

### ThinLTO

```
utils/fast-frontend/build.sh lto
```

### ThinLTO + PGO

1. Instrumented build:
   ```
   utils/fast-frontend/build.sh pgo-gen
   ```
2. Training: a clean build of any large Swift project, with the instrumented frontend:
   ```
   utils/fast-frontend/train.sh ../build/fast-pgo-gen/swift-macosx-arm64/bin/swift-frontend \
       ../build/fast-frontend.profdata -- <your clean build command>
   ```
   The command must use the given frontend. Drivers honor `SWIFT_DRIVER_SWIFT_FRONTEND_EXEC`, which
   `train.sh` sets. Forked workers write profiles too.
3. Profile-use build:
   ```
   utils/fast-frontend/build.sh pgo-use
   ```
   Set `PROFDATA=<file>` to use a profile from elsewhere.

The profile tunes the compiler to where it spends its time in general: type checking, code
generation and module loading. It does not depend on the project's exact sources, so edits to the
project keep the gain. Retrain after large changes to the compiler itself. Functions that changed
since training get no profile data: they are built as without PGO, not wrongly.

Measured on a cold build of a large SwiftUI app (about 190,000 lines):
- PGO: 17% fewer instructions and about 10% less CPU time in the frontend than the ThinLTO build.
  Objects are identical except the module-hash section.
- No post-link layout optimization (BOLT-style) is applied.

The scripts reproduce the configuration the fork is developed with. One step was applied directly
with CMake rather than through `build.sh`: passing the profile runtime to `swiftc` with
`CMAKE_Swift_FLAGS` for the instrumented build. That step through `build.sh` has not yet been run
end to end.
