// blobj: the baseline's object writer and merge, for callers that have no LLVM function objects
// (a compiler writing machine code straight from its own IR). Link baseline.cpp with -DBL_LIBRARY.
#pragma once
#include <cstdint>
#include <string>
#include <vector>

namespace swift_baseline {

// arm64 Mach-O relocation types used for code
enum NRelKind : uint8_t { N_BR26 = 2, N_PAGE21 = 3, N_PAGEOFF12 = 4, N_GOTPAGE = 5, N_GOTOFF = 6 };

struct NRel {
  uint32_t off;        // byte offset in the function
  uint8_t kind;        // NRelKind
  int64_t addend;
  std::string sym;     // Mach-O symbol name (with the leading '_')
  bool weakRef = false;
};

struct NFunc {
  std::string name;    // Mach-O symbol name
  bool hidden = false; // private extern
  bool local = false;  // not external at all
  uint16_t desc = 0;   // n_desc: 0x80 weak definition, 0x20 no dead strip
  std::vector<uint32_t> code;
  std::vector<NRel> rels;
  uint32_t unwind = 0x04000000; // compact unwind encoding (frame-based, no saved pairs)
};

// Constant bytes with a local symbol, in __TEXT,__const (string literal bytes, for example).
struct NData {
  std::string name;    // Mach-O symbol name
  std::string bytes;
  uint32_t align = 1;
};

// One MH_OBJECT with __text, __TEXT,__const (when `data` is not empty) and __compact_unwind. platform: 1 macOS, 2 iOS, 7 iOS simulator;
// minos as Mach-O encodes it (major << 16 | minor << 8).
std::string writeObject(uint32_t platform, uint32_t minos, const std::vector<NFunc> &fns, const std::vector<NData> &data = {});

// Merge object `base` into object `rest` (see baseline.cpp).
std::string merge(const std::string &rest, const std::string &base, std::string &err);

}  // namespace swift_baseline
