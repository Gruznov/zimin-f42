import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O17_27497
import Zimin.F42.Z3Tree.Checks.O17_27753
import Zimin.F42.Z3Tree.Checks.O17_28009
import Zimin.F42.Z3Tree.Checks.O17_28265
import Zimin.F42.Z3Tree.Checks.O17_28521
import Zimin.F42.Z3Tree.Checks.O17_28777

/-!
# Full tree — segment `SegO17_1` (length 17): `ordOk3` on the IDs 27497 … 28896

The interval of 6 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO17_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 27497 28897 :=
  igood_trans (igood_of_all ordOk3 27497 256 Zimin.F42.Z3Tree.Checks.O17_27497.chunk_checked : IGood ordOk3 27497 27753) (igood_trans (igood_of_all ordOk3 27753 256 Zimin.F42.Z3Tree.Checks.O17_27753.chunk_checked : IGood ordOk3 27753 28009) (igood_trans (igood_of_all ordOk3 28009 256 Zimin.F42.Z3Tree.Checks.O17_28009.chunk_checked : IGood ordOk3 28009 28265) (igood_trans (igood_of_all ordOk3 28265 256 Zimin.F42.Z3Tree.Checks.O17_28265.chunk_checked : IGood ordOk3 28265 28521) (igood_trans (igood_of_all ordOk3 28521 256 Zimin.F42.Z3Tree.Checks.O17_28521.chunk_checked : IGood ordOk3 28521 28777) (igood_of_all ordOk3 28777 120 Zimin.F42.Z3Tree.Checks.O17_28777.chunk_checked : IGood ordOk3 28777 28897)))))
end Zimin.F42.Z3Tree.Seg.SegO17_1
