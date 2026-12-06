import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O23_68187
import Zimin.F42.Z3Tree.Checks.O23_68443
import Zimin.F42.Z3Tree.Checks.O23_68699
import Zimin.F42.Z3Tree.Checks.O23_68955
import Zimin.F42.Z3Tree.Checks.O23_69211
import Zimin.F42.Z3Tree.Checks.O23_69467
import Zimin.F42.Z3Tree.Checks.O23_69723
import Zimin.F42.Z3Tree.Checks.O23_69979
import Zimin.F42.Z3Tree.Checks.O23_70235
import Zimin.F42.Z3Tree.Checks.O23_70491
import Zimin.F42.Z3Tree.Checks.O23_70747
import Zimin.F42.Z3Tree.Checks.O23_71003
import Zimin.F42.Z3Tree.Checks.O23_71259
import Zimin.F42.Z3Tree.Checks.O23_71515
import Zimin.F42.Z3Tree.Checks.O23_71771
import Zimin.F42.Z3Tree.Checks.O23_72027
import Zimin.F42.Z3Tree.Checks.O23_72283

/-!
# Full tree — segment `SegO23_0` (length 23): `ordOk3` on the IDs 68187 … 72390

The interval of 17 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO23_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 68187 72391 :=
  igood_trans (igood_of_all ordOk3 68187 256 Zimin.F42.Z3Tree.Checks.O23_68187.chunk_checked : IGood ordOk3 68187 68443) (igood_trans (igood_of_all ordOk3 68443 256 Zimin.F42.Z3Tree.Checks.O23_68443.chunk_checked : IGood ordOk3 68443 68699) (igood_trans (igood_of_all ordOk3 68699 256 Zimin.F42.Z3Tree.Checks.O23_68699.chunk_checked : IGood ordOk3 68699 68955) (igood_trans (igood_of_all ordOk3 68955 256 Zimin.F42.Z3Tree.Checks.O23_68955.chunk_checked : IGood ordOk3 68955 69211) (igood_trans (igood_of_all ordOk3 69211 256 Zimin.F42.Z3Tree.Checks.O23_69211.chunk_checked : IGood ordOk3 69211 69467) (igood_trans (igood_of_all ordOk3 69467 256 Zimin.F42.Z3Tree.Checks.O23_69467.chunk_checked : IGood ordOk3 69467 69723) (igood_trans (igood_of_all ordOk3 69723 256 Zimin.F42.Z3Tree.Checks.O23_69723.chunk_checked : IGood ordOk3 69723 69979) (igood_trans (igood_of_all ordOk3 69979 256 Zimin.F42.Z3Tree.Checks.O23_69979.chunk_checked : IGood ordOk3 69979 70235) (igood_trans (igood_of_all ordOk3 70235 256 Zimin.F42.Z3Tree.Checks.O23_70235.chunk_checked : IGood ordOk3 70235 70491) (igood_trans (igood_of_all ordOk3 70491 256 Zimin.F42.Z3Tree.Checks.O23_70491.chunk_checked : IGood ordOk3 70491 70747) (igood_trans (igood_of_all ordOk3 70747 256 Zimin.F42.Z3Tree.Checks.O23_70747.chunk_checked : IGood ordOk3 70747 71003) (igood_trans (igood_of_all ordOk3 71003 256 Zimin.F42.Z3Tree.Checks.O23_71003.chunk_checked : IGood ordOk3 71003 71259) (igood_trans (igood_of_all ordOk3 71259 256 Zimin.F42.Z3Tree.Checks.O23_71259.chunk_checked : IGood ordOk3 71259 71515) (igood_trans (igood_of_all ordOk3 71515 256 Zimin.F42.Z3Tree.Checks.O23_71515.chunk_checked : IGood ordOk3 71515 71771) (igood_trans (igood_of_all ordOk3 71771 256 Zimin.F42.Z3Tree.Checks.O23_71771.chunk_checked : IGood ordOk3 71771 72027) (igood_trans (igood_of_all ordOk3 72027 256 Zimin.F42.Z3Tree.Checks.O23_72027.chunk_checked : IGood ordOk3 72027 72283) (igood_of_all ordOk3 72283 108 Zimin.F42.Z3Tree.Checks.O23_72283.chunk_checked : IGood ordOk3 72283 72391))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO23_0
