import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O19_43555
import Zimin.F42.Z3Tree.Checks.O19_43811
import Zimin.F42.Z3Tree.Checks.O19_44067
import Zimin.F42.Z3Tree.Checks.O19_44323
import Zimin.F42.Z3Tree.Checks.O19_44579
import Zimin.F42.Z3Tree.Checks.O19_44835
import Zimin.F42.Z3Tree.Checks.O19_45091
import Zimin.F42.Z3Tree.Checks.O19_45347
import Zimin.F42.Z3Tree.Checks.O19_45603
import Zimin.F42.Z3Tree.Checks.O19_45859
import Zimin.F42.Z3Tree.Checks.O19_46115

/-!
# Full tree — segment `SegO19_1` (length 19): `ordOk3` on the IDs 43555 … 46290

The interval of 11 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO19_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 43555 46291 :=
  igood_trans (igood_of_all ordOk3 43555 256 Zimin.F42.Z3Tree.Checks.O19_43555.chunk_checked : IGood ordOk3 43555 43811) (igood_trans (igood_of_all ordOk3 43811 256 Zimin.F42.Z3Tree.Checks.O19_43811.chunk_checked : IGood ordOk3 43811 44067) (igood_trans (igood_of_all ordOk3 44067 256 Zimin.F42.Z3Tree.Checks.O19_44067.chunk_checked : IGood ordOk3 44067 44323) (igood_trans (igood_of_all ordOk3 44323 256 Zimin.F42.Z3Tree.Checks.O19_44323.chunk_checked : IGood ordOk3 44323 44579) (igood_trans (igood_of_all ordOk3 44579 256 Zimin.F42.Z3Tree.Checks.O19_44579.chunk_checked : IGood ordOk3 44579 44835) (igood_trans (igood_of_all ordOk3 44835 256 Zimin.F42.Z3Tree.Checks.O19_44835.chunk_checked : IGood ordOk3 44835 45091) (igood_trans (igood_of_all ordOk3 45091 256 Zimin.F42.Z3Tree.Checks.O19_45091.chunk_checked : IGood ordOk3 45091 45347) (igood_trans (igood_of_all ordOk3 45347 256 Zimin.F42.Z3Tree.Checks.O19_45347.chunk_checked : IGood ordOk3 45347 45603) (igood_trans (igood_of_all ordOk3 45603 256 Zimin.F42.Z3Tree.Checks.O19_45603.chunk_checked : IGood ordOk3 45603 45859) (igood_trans (igood_of_all ordOk3 45859 256 Zimin.F42.Z3Tree.Checks.O19_45859.chunk_checked : IGood ordOk3 45859 46115) (igood_of_all ordOk3 46115 176 Zimin.F42.Z3Tree.Checks.O19_46115.chunk_checked : IGood ordOk3 46115 46291))))))))))
end Zimin.F42.Z3Tree.Seg.SegO19_1
