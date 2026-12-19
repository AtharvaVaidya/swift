#!/bin/sh
# train.sh FRONTEND OUT.profdata -- COMMAND...: run COMMAND (a clean build of any large Swift project,
# made to use FRONTEND, e.g. through SWIFT_DRIVER_SWIFT_FRONTEND_EXEC) with profiling on, then merge
# the profiles into OUT.profdata. FRONTEND must come from `build.sh pgo-gen`.
set -e
FE="${1:?frontend}"; OUT="${2:?out.profdata}"; shift 2; [ "$1" = "--" ] && shift
DIR="$(mktemp -d)"; trap 'rm -rf "$DIR"' EXIT
# %4m: a pool of files merged under a lock, so forked workers and parallel jobs share them safely.
SWIFT_DRIVER_SWIFT_FRONTEND_EXEC="$FE" LLVM_PROFILE_FILE="$DIR/fe-%4m.profraw" "$@"
ls "$DIR"/*.profraw > /dev/null 2>&1 || { echo "no profiles written: did COMMAND run $FE?"; exit 1; }
xcrun llvm-profdata merge -o "$OUT" "$DIR"/*.profraw
echo "wrote $OUT"
