import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O19_37411
import Zimin.F42.Z3Tree.Checks.O19_37667
import Zimin.F42.Z3Tree.Checks.O19_37923
import Zimin.F42.Z3Tree.Checks.O19_38179
import Zimin.F42.Z3Tree.Checks.O19_38435
import Zimin.F42.Z3Tree.Checks.O19_38691
import Zimin.F42.Z3Tree.Checks.O19_38947
import Zimin.F42.Z3Tree.Checks.O19_39203
import Zimin.F42.Z3Tree.Checks.O19_39459
import Zimin.F42.Z3Tree.Checks.O19_39715
import Zimin.F42.Z3Tree.Checks.O19_39971
import Zimin.F42.Z3Tree.Checks.O19_40227
import Zimin.F42.Z3Tree.Checks.O19_40483
import Zimin.F42.Z3Tree.Checks.O19_40739
import Zimin.F42.Z3Tree.Checks.O19_40995
import Zimin.F42.Z3Tree.Checks.O19_41251
import Zimin.F42.Z3Tree.Checks.O19_41507
import Zimin.F42.Z3Tree.Checks.O19_41763
import Zimin.F42.Z3Tree.Checks.O19_42019
import Zimin.F42.Z3Tree.Checks.O19_42275
import Zimin.F42.Z3Tree.Checks.O19_42531
import Zimin.F42.Z3Tree.Checks.O19_42787
import Zimin.F42.Z3Tree.Checks.O19_43043
import Zimin.F42.Z3Tree.Checks.O19_43299

/-!
# Full tree — segment `SegO19_0` (length 19): `ordOk3` on the IDs 37411 … 43554

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO19_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 37411 43555 :=
  igood_trans (igood_of_all ordOk3 37411 256 Zimin.F42.Z3Tree.Checks.O19_37411.chunk_checked : IGood ordOk3 37411 37667) (igood_trans (igood_of_all ordOk3 37667 256 Zimin.F42.Z3Tree.Checks.O19_37667.chunk_checked : IGood ordOk3 37667 37923) (igood_trans (igood_of_all ordOk3 37923 256 Zimin.F42.Z3Tree.Checks.O19_37923.chunk_checked : IGood ordOk3 37923 38179) (igood_trans (igood_of_all ordOk3 38179 256 Zimin.F42.Z3Tree.Checks.O19_38179.chunk_checked : IGood ordOk3 38179 38435) (igood_trans (igood_of_all ordOk3 38435 256 Zimin.F42.Z3Tree.Checks.O19_38435.chunk_checked : IGood ordOk3 38435 38691) (igood_trans (igood_of_all ordOk3 38691 256 Zimin.F42.Z3Tree.Checks.O19_38691.chunk_checked : IGood ordOk3 38691 38947) (igood_trans (igood_of_all ordOk3 38947 256 Zimin.F42.Z3Tree.Checks.O19_38947.chunk_checked : IGood ordOk3 38947 39203) (igood_trans (igood_of_all ordOk3 39203 256 Zimin.F42.Z3Tree.Checks.O19_39203.chunk_checked : IGood ordOk3 39203 39459) (igood_trans (igood_of_all ordOk3 39459 256 Zimin.F42.Z3Tree.Checks.O19_39459.chunk_checked : IGood ordOk3 39459 39715) (igood_trans (igood_of_all ordOk3 39715 256 Zimin.F42.Z3Tree.Checks.O19_39715.chunk_checked : IGood ordOk3 39715 39971) (igood_trans (igood_of_all ordOk3 39971 256 Zimin.F42.Z3Tree.Checks.O19_39971.chunk_checked : IGood ordOk3 39971 40227) (igood_trans (igood_of_all ordOk3 40227 256 Zimin.F42.Z3Tree.Checks.O19_40227.chunk_checked : IGood ordOk3 40227 40483) (igood_trans (igood_of_all ordOk3 40483 256 Zimin.F42.Z3Tree.Checks.O19_40483.chunk_checked : IGood ordOk3 40483 40739) (igood_trans (igood_of_all ordOk3 40739 256 Zimin.F42.Z3Tree.Checks.O19_40739.chunk_checked : IGood ordOk3 40739 40995) (igood_trans (igood_of_all ordOk3 40995 256 Zimin.F42.Z3Tree.Checks.O19_40995.chunk_checked : IGood ordOk3 40995 41251) (igood_trans (igood_of_all ordOk3 41251 256 Zimin.F42.Z3Tree.Checks.O19_41251.chunk_checked : IGood ordOk3 41251 41507) (igood_trans (igood_of_all ordOk3 41507 256 Zimin.F42.Z3Tree.Checks.O19_41507.chunk_checked : IGood ordOk3 41507 41763) (igood_trans (igood_of_all ordOk3 41763 256 Zimin.F42.Z3Tree.Checks.O19_41763.chunk_checked : IGood ordOk3 41763 42019) (igood_trans (igood_of_all ordOk3 42019 256 Zimin.F42.Z3Tree.Checks.O19_42019.chunk_checked : IGood ordOk3 42019 42275) (igood_trans (igood_of_all ordOk3 42275 256 Zimin.F42.Z3Tree.Checks.O19_42275.chunk_checked : IGood ordOk3 42275 42531) (igood_trans (igood_of_all ordOk3 42531 256 Zimin.F42.Z3Tree.Checks.O19_42531.chunk_checked : IGood ordOk3 42531 42787) (igood_trans (igood_of_all ordOk3 42787 256 Zimin.F42.Z3Tree.Checks.O19_42787.chunk_checked : IGood ordOk3 42787 43043) (igood_trans (igood_of_all ordOk3 43043 256 Zimin.F42.Z3Tree.Checks.O19_43043.chunk_checked : IGood ordOk3 43043 43299) (igood_of_all ordOk3 43299 256 Zimin.F42.Z3Tree.Checks.O19_43299.chunk_checked : IGood ordOk3 43299 43555)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO19_0
