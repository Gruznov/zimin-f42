import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B16_21259

/-!
# Full tree — segment `SegB17_2` (length 17): the checked branches of the parents 21259 … 21352, live children below 28897

The interval of 1 check module, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB17_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 28897 21259 21353 :=
  (Zimin.F42.Z3Tree.Checks.B16_21259.chunk_sem : ISem 28897 21259 21353)
end Zimin.F42.Z3Tree.Seg.SegB17_2
