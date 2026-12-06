import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Order24
import Zimin.F42.Z3Tree.Checks.O24_72647
import Zimin.F42.Z3Tree.Checks.O24_72903
import Zimin.F42.Z3Tree.Checks.O24_73159
import Zimin.F42.Z3Tree.Checks.O24_73415
import Zimin.F42.Z3Tree.Checks.O24_73671
import Zimin.F42.Z3Tree.Checks.O24_73927
import Zimin.F42.Z3Tree.Checks.O24_74183
import Zimin.F42.Z3Tree.Checks.O24_74439
import Zimin.F42.Z3Tree.Checks.O24_74695
import Zimin.F42.Z3Tree.Checks.O24_74951

/-!
# Full tree — segment `SegO24_0` (length 24): `ordOk3` on the IDs 72391 … 75036

The interval of 10 check modules and `Order24`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO24_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 72391 75037 :=
  igood_trans (igood_of_all ordOk3 72391 256 Zimin.F42.Z3Full.Checks.Order24.chunk_checked : IGood ordOk3 72391 72647) (igood_trans (igood_of_all ordOk3 72647 256 Zimin.F42.Z3Tree.Checks.O24_72647.chunk_checked : IGood ordOk3 72647 72903) (igood_trans (igood_of_all ordOk3 72903 256 Zimin.F42.Z3Tree.Checks.O24_72903.chunk_checked : IGood ordOk3 72903 73159) (igood_trans (igood_of_all ordOk3 73159 256 Zimin.F42.Z3Tree.Checks.O24_73159.chunk_checked : IGood ordOk3 73159 73415) (igood_trans (igood_of_all ordOk3 73415 256 Zimin.F42.Z3Tree.Checks.O24_73415.chunk_checked : IGood ordOk3 73415 73671) (igood_trans (igood_of_all ordOk3 73671 256 Zimin.F42.Z3Tree.Checks.O24_73671.chunk_checked : IGood ordOk3 73671 73927) (igood_trans (igood_of_all ordOk3 73927 256 Zimin.F42.Z3Tree.Checks.O24_73927.chunk_checked : IGood ordOk3 73927 74183) (igood_trans (igood_of_all ordOk3 74183 256 Zimin.F42.Z3Tree.Checks.O24_74183.chunk_checked : IGood ordOk3 74183 74439) (igood_trans (igood_of_all ordOk3 74439 256 Zimin.F42.Z3Tree.Checks.O24_74439.chunk_checked : IGood ordOk3 74439 74695) (igood_trans (igood_of_all ordOk3 74695 256 Zimin.F42.Z3Tree.Checks.O24_74695.chunk_checked : IGood ordOk3 74695 74951) (igood_of_all ordOk3 74951 86 Zimin.F42.Z3Tree.Checks.O24_74951.chunk_checked : IGood ordOk3 74951 75037))))))))))
end Zimin.F42.Z3Tree.Seg.SegO24_0
