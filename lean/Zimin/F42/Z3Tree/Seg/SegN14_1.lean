import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N14_09775
import Zimin.F42.Z3Tree.Checks.N14_09903
import Zimin.F42.Z3Tree.Checks.N14_10031
import Zimin.F42.Z3Tree.Checks.N14_10159

/-!
# Full tree — segment `SegN14_1` (length 14): `node` on the IDs 9775 … 10262

The interval of 4 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN14_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 9775 10263 :=
  good_trans (FullSem.good_of_checks303 9775 128 Zimin.F42.Z3Tree.Checks.N14_09775.chunk_checked : Good rows303 tails303 9775 9903) (good_trans (FullSem.good_of_checks303 9903 128 Zimin.F42.Z3Tree.Checks.N14_09903.chunk_checked : Good rows303 tails303 9903 10031) (good_trans (FullSem.good_of_checks303 10031 128 Zimin.F42.Z3Tree.Checks.N14_10031.chunk_checked : Good rows303 tails303 10031 10159) (FullSem.good_of_checks303 10159 104 Zimin.F42.Z3Tree.Checks.N14_10159.chunk_checked : Good rows303 tails303 10159 10263)))
end Zimin.F42.Z3Tree.Seg.SegN14_1
