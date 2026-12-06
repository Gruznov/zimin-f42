import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O14_06703
import Zimin.F42.Z3Tree.Checks.O14_06959
import Zimin.F42.Z3Tree.Checks.O14_07215
import Zimin.F42.Z3Tree.Checks.O14_07471
import Zimin.F42.Z3Tree.Checks.O14_07727
import Zimin.F42.Z3Tree.Checks.O14_07983
import Zimin.F42.Z3Tree.Checks.O14_08239
import Zimin.F42.Z3Tree.Checks.O14_08495
import Zimin.F42.Z3Tree.Checks.O14_08751
import Zimin.F42.Z3Tree.Checks.O14_09007
import Zimin.F42.Z3Tree.Checks.O14_09263
import Zimin.F42.Z3Tree.Checks.O14_09519
import Zimin.F42.Z3Tree.Checks.O14_09775
import Zimin.F42.Z3Tree.Checks.O14_10031

/-!
# Full tree — segment `SegO14_0` (length 14): `ordOk3` on the IDs 6703 … 10262

The interval of 14 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO14_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 6703 10263 :=
  igood_trans (igood_of_all ordOk3 6703 256 Zimin.F42.Z3Tree.Checks.O14_06703.chunk_checked : IGood ordOk3 6703 6959) (igood_trans (igood_of_all ordOk3 6959 256 Zimin.F42.Z3Tree.Checks.O14_06959.chunk_checked : IGood ordOk3 6959 7215) (igood_trans (igood_of_all ordOk3 7215 256 Zimin.F42.Z3Tree.Checks.O14_07215.chunk_checked : IGood ordOk3 7215 7471) (igood_trans (igood_of_all ordOk3 7471 256 Zimin.F42.Z3Tree.Checks.O14_07471.chunk_checked : IGood ordOk3 7471 7727) (igood_trans (igood_of_all ordOk3 7727 256 Zimin.F42.Z3Tree.Checks.O14_07727.chunk_checked : IGood ordOk3 7727 7983) (igood_trans (igood_of_all ordOk3 7983 256 Zimin.F42.Z3Tree.Checks.O14_07983.chunk_checked : IGood ordOk3 7983 8239) (igood_trans (igood_of_all ordOk3 8239 256 Zimin.F42.Z3Tree.Checks.O14_08239.chunk_checked : IGood ordOk3 8239 8495) (igood_trans (igood_of_all ordOk3 8495 256 Zimin.F42.Z3Tree.Checks.O14_08495.chunk_checked : IGood ordOk3 8495 8751) (igood_trans (igood_of_all ordOk3 8751 256 Zimin.F42.Z3Tree.Checks.O14_08751.chunk_checked : IGood ordOk3 8751 9007) (igood_trans (igood_of_all ordOk3 9007 256 Zimin.F42.Z3Tree.Checks.O14_09007.chunk_checked : IGood ordOk3 9007 9263) (igood_trans (igood_of_all ordOk3 9263 256 Zimin.F42.Z3Tree.Checks.O14_09263.chunk_checked : IGood ordOk3 9263 9519) (igood_trans (igood_of_all ordOk3 9519 256 Zimin.F42.Z3Tree.Checks.O14_09519.chunk_checked : IGood ordOk3 9519 9775) (igood_trans (igood_of_all ordOk3 9775 256 Zimin.F42.Z3Tree.Checks.O14_09775.chunk_checked : IGood ordOk3 9775 10031) (igood_of_all ordOk3 10031 232 Zimin.F42.Z3Tree.Checks.O14_10031.chunk_checked : IGood ordOk3 10031 10263)))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO14_0
