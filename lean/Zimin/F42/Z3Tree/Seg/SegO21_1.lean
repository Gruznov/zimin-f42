import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O21_60955
import Zimin.F42.Z3Tree.Checks.O21_61211
import Zimin.F42.Z3Tree.Checks.O21_61467
import Zimin.F42.Z3Tree.Checks.O21_61723
import Zimin.F42.Z3Tree.Checks.O21_61979
import Zimin.F42.Z3Tree.Checks.O21_62235

/-!
# Full tree — segment `SegO21_1` (length 21): `ordOk3` on the IDs 60955 … 62274

The interval of 6 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO21_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 60955 62275 :=
  igood_trans (igood_of_all ordOk3 60955 256 Zimin.F42.Z3Tree.Checks.O21_60955.chunk_checked : IGood ordOk3 60955 61211) (igood_trans (igood_of_all ordOk3 61211 256 Zimin.F42.Z3Tree.Checks.O21_61211.chunk_checked : IGood ordOk3 61211 61467) (igood_trans (igood_of_all ordOk3 61467 256 Zimin.F42.Z3Tree.Checks.O21_61467.chunk_checked : IGood ordOk3 61467 61723) (igood_trans (igood_of_all ordOk3 61723 256 Zimin.F42.Z3Tree.Checks.O21_61723.chunk_checked : IGood ordOk3 61723 61979) (igood_trans (igood_of_all ordOk3 61979 256 Zimin.F42.Z3Tree.Checks.O21_61979.chunk_checked : IGood ordOk3 61979 62235) (igood_of_all ordOk3 62235 40 Zimin.F42.Z3Tree.Checks.O21_62235.chunk_checked : IGood ordOk3 62235 62275)))))
end Zimin.F42.Z3Tree.Seg.SegO21_1
