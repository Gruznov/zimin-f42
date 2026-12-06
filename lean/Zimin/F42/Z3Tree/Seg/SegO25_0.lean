import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O25_75037
import Zimin.F42.Z3Tree.Checks.O25_75293
import Zimin.F42.Z3Tree.Checks.O25_75549
import Zimin.F42.Z3Tree.Checks.O25_75805
import Zimin.F42.Z3Tree.Checks.O25_76061
import Zimin.F42.Z3Tree.Checks.O25_76317

/-!
# Full tree — segment `SegO25_0` (length 25): `ordOk3` on the IDs 75037 … 76468

The interval of 6 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO25_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 75037 76469 :=
  igood_trans (igood_of_all ordOk3 75037 256 Zimin.F42.Z3Tree.Checks.O25_75037.chunk_checked : IGood ordOk3 75037 75293) (igood_trans (igood_of_all ordOk3 75293 256 Zimin.F42.Z3Tree.Checks.O25_75293.chunk_checked : IGood ordOk3 75293 75549) (igood_trans (igood_of_all ordOk3 75549 256 Zimin.F42.Z3Tree.Checks.O25_75549.chunk_checked : IGood ordOk3 75549 75805) (igood_trans (igood_of_all ordOk3 75805 256 Zimin.F42.Z3Tree.Checks.O25_75805.chunk_checked : IGood ordOk3 75805 76061) (igood_trans (igood_of_all ordOk3 76061 256 Zimin.F42.Z3Tree.Checks.O25_76061.chunk_checked : IGood ordOk3 76061 76317) (igood_of_all ordOk3 76317 152 Zimin.F42.Z3Tree.Checks.O25_76317.chunk_checked : IGood ordOk3 76317 76469)))))
end Zimin.F42.Z3Tree.Seg.SegO25_0
