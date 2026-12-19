// Shared definitions for the baseline (stencil) code generator.
#pragma once
#include <cstdint>
#include <string>
#include <vector>

namespace bl {

// Every value slot is addressed as [x19 + 8*k]. In a stencil, slot hole k is compiled
// as [base + SENT_BASE + SENT_STEP*k] and later patched to the real slot index.
constexpr unsigned SENT_BASE = 16384;
constexpr unsigned SENT_STEP = 128;
constexpr unsigned SENT_MAX = 128;  // holes per stencil
constexpr unsigned FRAME_REG = 19;  // frame base register in emitted code

enum RelKind : uint8_t { R_BR26 = 2, R_PAGE21 = 3, R_PAGEOFF12 = 4, R_GOTPAGE = 5, R_GOTOFF = 6 };

struct SReloc {
  uint32_t word;   // instruction index inside stencil
  uint8_t kind;    // RelKind
  int64_t addend;
  std::string sym; // Mach-O symbol name; "___bl_callee" = substitute the call target
};

struct SHole {
  uint32_t word;  // instruction index (an LDRXui / STRXui with Rn already = x19, imm = 0)
  uint16_t idx;   // hole index
};

struct Stencil {
  bool ok = false;
  std::string why;            // reason when !ok
  std::vector<uint32_t> code; // instruction words
  std::vector<SHole> holes;
  std::vector<SReloc> relocs;
  uint32_t csrMask = 0;       // bit n set: x(n) in 20..28 is written
  uint32_t spFrame = 0;       // bytes of scratch the stencil uses at [sp, sp+spFrame)
  uint32_t outRegs = 0;       // (return/tail stencils) GPRs written, so the epilogue keeps them
  int32_t tail = -1;          // (tail stencils) index of the final branch
};

} // namespace bl
