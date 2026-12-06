import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O20_52691
import Zimin.F42.Z3Tree.Checks.O20_52947
import Zimin.F42.Z3Tree.Checks.O20_53203
import Zimin.F42.Z3Tree.Checks.O20_53459
import Zimin.F42.Z3Tree.Checks.O20_53715
import Zimin.F42.Z3Tree.Checks.O20_53971
import Zimin.F42.Z3Tree.Checks.O20_54227
import Zimin.F42.Z3Tree.Checks.O20_54483
import Zimin.F42.Z3Tree.Checks.O20_54739

/-!
# Full tree — segment `SegO20_1` (length 20): `ordOk3` on the IDs 52691 … 54810

The interval of 9 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO20_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 52691 54811 :=
  igood_trans (igood_of_all ordOk3 52691 256 Zimin.F42.Z3Tree.Checks.O20_52691.chunk_checked : IGood ordOk3 52691 52947) (igood_trans (igood_of_all ordOk3 52947 256 Zimin.F42.Z3Tree.Checks.O20_52947.chunk_checked : IGood ordOk3 52947 53203) (igood_trans (igood_of_all ordOk3 53203 256 Zimin.F42.Z3Tree.Checks.O20_53203.chunk_checked : IGood ordOk3 53203 53459) (igood_trans (igood_of_all ordOk3 53459 256 Zimin.F42.Z3Tree.Checks.O20_53459.chunk_checked : IGood ordOk3 53459 53715) (igood_trans (igood_of_all ordOk3 53715 256 Zimin.F42.Z3Tree.Checks.O20_53715.chunk_checked : IGood ordOk3 53715 53971) (igood_trans (igood_of_all ordOk3 53971 256 Zimin.F42.Z3Tree.Checks.O20_53971.chunk_checked : IGood ordOk3 53971 54227) (igood_trans (igood_of_all ordOk3 54227 256 Zimin.F42.Z3Tree.Checks.O20_54227.chunk_checked : IGood ordOk3 54227 54483) (igood_trans (igood_of_all ordOk3 54483 256 Zimin.F42.Z3Tree.Checks.O20_54483.chunk_checked : IGood ordOk3 54483 54739) (igood_of_all ordOk3 54739 72 Zimin.F42.Z3Tree.Checks.O20_54739.chunk_checked : IGood ordOk3 54739 54811))))))))
end Zimin.F42.Z3Tree.Seg.SegO20_1
