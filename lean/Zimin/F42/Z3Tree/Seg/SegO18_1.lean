import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O18_35041
import Zimin.F42.Z3Tree.Checks.O18_35297
import Zimin.F42.Z3Tree.Checks.O18_35553
import Zimin.F42.Z3Tree.Checks.O18_35809
import Zimin.F42.Z3Tree.Checks.O18_36065
import Zimin.F42.Z3Tree.Checks.O18_36321
import Zimin.F42.Z3Tree.Checks.O18_36577
import Zimin.F42.Z3Tree.Checks.O18_36833
import Zimin.F42.Z3Tree.Checks.O18_37089
import Zimin.F42.Z3Tree.Checks.O18_37345

/-!
# Full tree — segment `SegO18_1` (length 18): `ordOk3` on the IDs 35041 … 37410

The interval of 10 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO18_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 35041 37411 :=
  igood_trans (igood_of_all ordOk3 35041 256 Zimin.F42.Z3Tree.Checks.O18_35041.chunk_checked : IGood ordOk3 35041 35297) (igood_trans (igood_of_all ordOk3 35297 256 Zimin.F42.Z3Tree.Checks.O18_35297.chunk_checked : IGood ordOk3 35297 35553) (igood_trans (igood_of_all ordOk3 35553 256 Zimin.F42.Z3Tree.Checks.O18_35553.chunk_checked : IGood ordOk3 35553 35809) (igood_trans (igood_of_all ordOk3 35809 256 Zimin.F42.Z3Tree.Checks.O18_35809.chunk_checked : IGood ordOk3 35809 36065) (igood_trans (igood_of_all ordOk3 36065 256 Zimin.F42.Z3Tree.Checks.O18_36065.chunk_checked : IGood ordOk3 36065 36321) (igood_trans (igood_of_all ordOk3 36321 256 Zimin.F42.Z3Tree.Checks.O18_36321.chunk_checked : IGood ordOk3 36321 36577) (igood_trans (igood_of_all ordOk3 36577 256 Zimin.F42.Z3Tree.Checks.O18_36577.chunk_checked : IGood ordOk3 36577 36833) (igood_trans (igood_of_all ordOk3 36833 256 Zimin.F42.Z3Tree.Checks.O18_36833.chunk_checked : IGood ordOk3 36833 37089) (igood_trans (igood_of_all ordOk3 37089 256 Zimin.F42.Z3Tree.Checks.O18_37089.chunk_checked : IGood ordOk3 37089 37345) (igood_of_all ordOk3 37345 66 Zimin.F42.Z3Tree.Checks.O18_37345.chunk_checked : IGood ordOk3 37345 37411)))))))))
end Zimin.F42.Z3Tree.Seg.SegO18_1
