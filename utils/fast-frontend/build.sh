#!/bin/sh
# build.sh MODE [BUILD_SUBDIR]: build swift-frontend for macOS arm64 from this checkout.
#   MODE lto      ThinLTO, no profile
#   MODE pgo-gen  IR-instrumented (writes profiles when run; use train.sh)
#   MODE pgo-use  ThinLTO + profile-guided, from $PROFDATA (default: <build dir>/../fast-frontend.profdata)
# Run from anywhere; the checkout layout is the usual one (swift/, llvm-project/, ... side by side).
set -e
MODE="${1:?usage: build.sh lto|pgo-gen|pgo-use [subdir]}"
SUBDIR="${2:-fast-$MODE}"
SWIFT="$(cd "$(dirname "$0")/../.." && pwd)"
WORK="$(dirname "$SWIFT")"
# Match the host toolchain's version strings so its prebuilt SDK modules are accepted.
VER="$(xcrun swift-frontend -version 2>&1 | sed -n 's/.*swiftlang-\([0-9.]*\) clang-\([0-9.]*\).*/\1 \2/p')"
SWIFTV="${VER% *}"; CLANGV="${VER#* }"
CM="-DSWIFT_VENDOR=Apple -DSWIFT_COMPILER_VERSION=$SWIFTV -DCLANG_COMPILER_VERSION=$CLANGV"
case "$MODE" in
  lto) CM="$CM -DLLVM_ENABLE_LTO=thin -DSWIFT_TOOLS_ENABLE_LTO=thin" ;;
  pgo-gen)
    RT="$(dirname "$(xcrun -f clang)")/../lib/clang/$(xcrun clang -dumpversion | cut -d. -f1)/lib/darwin/libclang_rt.profile_osx.a"
    [ -f "$RT" ] || { echo "profile runtime not found: $RT"; exit 1; }
    # Swift-linked libraries do not get the C++ linker flags; pass the runtime to swiftc too.
    CM="$CM -DLLVM_BUILD_INSTRUMENTED=IR -DCMAKE_SHARED_LINKER_FLAGS=$RT -DCMAKE_EXE_LINKER_FLAGS=$RT -DCMAKE_MODULE_LINKER_FLAGS=$RT -DCMAKE_Swift_FLAGS=-Xlinker\ $RT" ;;
  pgo-use)
    PROFDATA="${PROFDATA:-$WORK/build/fast-frontend.profdata}"
    [ -f "$PROFDATA" ] || { echo "no profile: $PROFDATA (run train.sh, or set PROFDATA)"; exit 1; }
    CM="$CM -DLLVM_ENABLE_LTO=thin -DSWIFT_TOOLS_ENABLE_LTO=thin -DLLVM_PROFDATA_FILE=$PROFDATA" ;;
  *) echo "unknown mode $MODE"; exit 1 ;;
esac
cd "$SWIFT"
python3 utils/build-script --release --no-assertions --skip-build-benchmarks \
  --llvm-targets-to-build AArch64 --skip-ios --skip-tvos --skip-watchos --skip-xros \
  --build-swift-dynamic-stdlib=0 --build-swift-static-stdlib=0 \
  --build-swift-dynamic-sdk-overlay=0 --build-swift-static-sdk-overlay=0 \
  --swift-include-tests=0 --llvm-include-tests=0 --skip-build-compiler-rt \
  --skip-build-clang-tools-extra --bootstrapping=hosttools --skip-early-swift-driver \
  --build-swift-libexec=0 --build-swift-remote-mirror=0 \
  --build-subdir="$SUBDIR" --extra-cmake-options="$CM" || true
# build-script stops at targets this configuration does not have; the frontend is what matters.
ninja -C "$WORK/build/$SUBDIR/swift-macosx-arm64" bin/swift-frontend
echo "built $WORK/build/$SUBDIR/swift-macosx-arm64/bin/swift-frontend"
