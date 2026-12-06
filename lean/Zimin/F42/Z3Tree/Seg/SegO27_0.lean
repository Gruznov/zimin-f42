import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O27_77109

/-!
# Full tree — segment `SegO27_0` (length 27): `ordOk3` on the IDs 77109 … 77332

The interval of 1 check module, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO27_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 77109 77333 :=
  (igood_of_all ordOk3 77109 224 Zimin.F42.Z3Tree.Checks.O27_77109.chunk_checked : IGood ordOk3 77109 77333)
end Zimin.F42.Z3Tree.Seg.SegO27_0
