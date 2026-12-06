import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O17_21353
import Zimin.F42.Z3Tree.Checks.O17_21609
import Zimin.F42.Z3Tree.Checks.O17_21865
import Zimin.F42.Z3Tree.Checks.O17_22121
import Zimin.F42.Z3Tree.Checks.O17_22377
import Zimin.F42.Z3Tree.Checks.O17_22633
import Zimin.F42.Z3Tree.Checks.O17_22889
import Zimin.F42.Z3Tree.Checks.O17_23145
import Zimin.F42.Z3Tree.Checks.O17_23401
import Zimin.F42.Z3Tree.Checks.O17_23657
import Zimin.F42.Z3Tree.Checks.O17_23913
import Zimin.F42.Z3Tree.Checks.O17_24169
import Zimin.F42.Z3Tree.Checks.O17_24425
import Zimin.F42.Z3Tree.Checks.O17_24681
import Zimin.F42.Z3Tree.Checks.O17_24937
import Zimin.F42.Z3Tree.Checks.O17_25193
import Zimin.F42.Z3Tree.Checks.O17_25449
import Zimin.F42.Z3Tree.Checks.O17_25705
import Zimin.F42.Z3Tree.Checks.O17_25961
import Zimin.F42.Z3Tree.Checks.O17_26217
import Zimin.F42.Z3Tree.Checks.O17_26473
import Zimin.F42.Z3Tree.Checks.O17_26729
import Zimin.F42.Z3Tree.Checks.O17_26985
import Zimin.F42.Z3Tree.Checks.O17_27241

/-!
# Full tree — segment `SegO17_0` (length 17): `ordOk3` on the IDs 21353 … 27496

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO17_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 21353 27497 :=
  igood_trans (igood_of_all ordOk3 21353 256 Zimin.F42.Z3Tree.Checks.O17_21353.chunk_checked : IGood ordOk3 21353 21609) (igood_trans (igood_of_all ordOk3 21609 256 Zimin.F42.Z3Tree.Checks.O17_21609.chunk_checked : IGood ordOk3 21609 21865) (igood_trans (igood_of_all ordOk3 21865 256 Zimin.F42.Z3Tree.Checks.O17_21865.chunk_checked : IGood ordOk3 21865 22121) (igood_trans (igood_of_all ordOk3 22121 256 Zimin.F42.Z3Tree.Checks.O17_22121.chunk_checked : IGood ordOk3 22121 22377) (igood_trans (igood_of_all ordOk3 22377 256 Zimin.F42.Z3Tree.Checks.O17_22377.chunk_checked : IGood ordOk3 22377 22633) (igood_trans (igood_of_all ordOk3 22633 256 Zimin.F42.Z3Tree.Checks.O17_22633.chunk_checked : IGood ordOk3 22633 22889) (igood_trans (igood_of_all ordOk3 22889 256 Zimin.F42.Z3Tree.Checks.O17_22889.chunk_checked : IGood ordOk3 22889 23145) (igood_trans (igood_of_all ordOk3 23145 256 Zimin.F42.Z3Tree.Checks.O17_23145.chunk_checked : IGood ordOk3 23145 23401) (igood_trans (igood_of_all ordOk3 23401 256 Zimin.F42.Z3Tree.Checks.O17_23401.chunk_checked : IGood ordOk3 23401 23657) (igood_trans (igood_of_all ordOk3 23657 256 Zimin.F42.Z3Tree.Checks.O17_23657.chunk_checked : IGood ordOk3 23657 23913) (igood_trans (igood_of_all ordOk3 23913 256 Zimin.F42.Z3Tree.Checks.O17_23913.chunk_checked : IGood ordOk3 23913 24169) (igood_trans (igood_of_all ordOk3 24169 256 Zimin.F42.Z3Tree.Checks.O17_24169.chunk_checked : IGood ordOk3 24169 24425) (igood_trans (igood_of_all ordOk3 24425 256 Zimin.F42.Z3Tree.Checks.O17_24425.chunk_checked : IGood ordOk3 24425 24681) (igood_trans (igood_of_all ordOk3 24681 256 Zimin.F42.Z3Tree.Checks.O17_24681.chunk_checked : IGood ordOk3 24681 24937) (igood_trans (igood_of_all ordOk3 24937 256 Zimin.F42.Z3Tree.Checks.O17_24937.chunk_checked : IGood ordOk3 24937 25193) (igood_trans (igood_of_all ordOk3 25193 256 Zimin.F42.Z3Tree.Checks.O17_25193.chunk_checked : IGood ordOk3 25193 25449) (igood_trans (igood_of_all ordOk3 25449 256 Zimin.F42.Z3Tree.Checks.O17_25449.chunk_checked : IGood ordOk3 25449 25705) (igood_trans (igood_of_all ordOk3 25705 256 Zimin.F42.Z3Tree.Checks.O17_25705.chunk_checked : IGood ordOk3 25705 25961) (igood_trans (igood_of_all ordOk3 25961 256 Zimin.F42.Z3Tree.Checks.O17_25961.chunk_checked : IGood ordOk3 25961 26217) (igood_trans (igood_of_all ordOk3 26217 256 Zimin.F42.Z3Tree.Checks.O17_26217.chunk_checked : IGood ordOk3 26217 26473) (igood_trans (igood_of_all ordOk3 26473 256 Zimin.F42.Z3Tree.Checks.O17_26473.chunk_checked : IGood ordOk3 26473 26729) (igood_trans (igood_of_all ordOk3 26729 256 Zimin.F42.Z3Tree.Checks.O17_26729.chunk_checked : IGood ordOk3 26729 26985) (igood_trans (igood_of_all ordOk3 26985 256 Zimin.F42.Z3Tree.Checks.O17_26985.chunk_checked : IGood ordOk3 26985 27241) (igood_of_all ordOk3 27241 256 Zimin.F42.Z3Tree.Checks.O17_27241.chunk_checked : IGood ordOk3 27241 27497)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO17_0
