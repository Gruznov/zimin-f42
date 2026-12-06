import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N27_77109
import Zimin.F42.Z3Tree.Checks.N27_77237

/-!
# Full tree — segment `SegN27_0` (length 27): `node` on the IDs 77109 … 77332

The interval of 2 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN27_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 77109 77333 :=
  good_trans (FullSem.good_of_checks303 77109 128 Zimin.F42.Z3Tree.Checks.N27_77109.chunk_checked : Good rows303 tails303 77109 77237) (FullSem.good_of_checks303 77237 96 Zimin.F42.Z3Tree.Checks.N27_77237.chunk_checked : Good rows303 tails303 77237 77333)
end Zimin.F42.Z3Tree.Seg.SegN27_0
