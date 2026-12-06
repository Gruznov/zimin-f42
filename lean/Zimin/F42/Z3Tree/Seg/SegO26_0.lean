import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O26_76469
import Zimin.F42.Z3Tree.Checks.O26_76725
import Zimin.F42.Z3Tree.Checks.O26_76981

/-!
# Full tree — segment `SegO26_0` (length 26): `ordOk3` on the IDs 76469 … 77108

The interval of 3 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO26_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 76469 77109 :=
  igood_trans (igood_of_all ordOk3 76469 256 Zimin.F42.Z3Tree.Checks.O26_76469.chunk_checked : IGood ordOk3 76469 76725) (igood_trans (igood_of_all ordOk3 76725 256 Zimin.F42.Z3Tree.Checks.O26_76725.chunk_checked : IGood ordOk3 76725 76981) (igood_of_all ordOk3 76981 128 Zimin.F42.Z3Tree.Checks.O26_76981.chunk_checked : IGood ordOk3 76981 77109))
end Zimin.F42.Z3Tree.Seg.SegO26_0
