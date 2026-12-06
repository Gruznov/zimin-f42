import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O15_10263
import Zimin.F42.Z3Tree.Checks.O15_10519
import Zimin.F42.Z3Tree.Checks.O15_10775
import Zimin.F42.Z3Tree.Checks.O15_11031
import Zimin.F42.Z3Tree.Checks.O15_11287
import Zimin.F42.Z3Tree.Checks.O15_11543
import Zimin.F42.Z3Tree.Checks.O15_11799
import Zimin.F42.Z3Tree.Checks.O15_12055
import Zimin.F42.Z3Tree.Checks.O15_12311
import Zimin.F42.Z3Tree.Checks.O15_12567
import Zimin.F42.Z3Tree.Checks.O15_12823
import Zimin.F42.Z3Tree.Checks.O15_13079
import Zimin.F42.Z3Tree.Checks.O15_13335
import Zimin.F42.Z3Tree.Checks.O15_13591
import Zimin.F42.Z3Tree.Checks.O15_13847
import Zimin.F42.Z3Tree.Checks.O15_14103
import Zimin.F42.Z3Tree.Checks.O15_14359
import Zimin.F42.Z3Tree.Checks.O15_14615
import Zimin.F42.Z3Tree.Checks.O15_14871

/-!
# Full tree — segment `SegO15_0` (length 15): `ordOk3` on the IDs 10263 … 15114

The interval of 19 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO15_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 10263 15115 :=
  igood_trans (igood_of_all ordOk3 10263 256 Zimin.F42.Z3Tree.Checks.O15_10263.chunk_checked : IGood ordOk3 10263 10519) (igood_trans (igood_of_all ordOk3 10519 256 Zimin.F42.Z3Tree.Checks.O15_10519.chunk_checked : IGood ordOk3 10519 10775) (igood_trans (igood_of_all ordOk3 10775 256 Zimin.F42.Z3Tree.Checks.O15_10775.chunk_checked : IGood ordOk3 10775 11031) (igood_trans (igood_of_all ordOk3 11031 256 Zimin.F42.Z3Tree.Checks.O15_11031.chunk_checked : IGood ordOk3 11031 11287) (igood_trans (igood_of_all ordOk3 11287 256 Zimin.F42.Z3Tree.Checks.O15_11287.chunk_checked : IGood ordOk3 11287 11543) (igood_trans (igood_of_all ordOk3 11543 256 Zimin.F42.Z3Tree.Checks.O15_11543.chunk_checked : IGood ordOk3 11543 11799) (igood_trans (igood_of_all ordOk3 11799 256 Zimin.F42.Z3Tree.Checks.O15_11799.chunk_checked : IGood ordOk3 11799 12055) (igood_trans (igood_of_all ordOk3 12055 256 Zimin.F42.Z3Tree.Checks.O15_12055.chunk_checked : IGood ordOk3 12055 12311) (igood_trans (igood_of_all ordOk3 12311 256 Zimin.F42.Z3Tree.Checks.O15_12311.chunk_checked : IGood ordOk3 12311 12567) (igood_trans (igood_of_all ordOk3 12567 256 Zimin.F42.Z3Tree.Checks.O15_12567.chunk_checked : IGood ordOk3 12567 12823) (igood_trans (igood_of_all ordOk3 12823 256 Zimin.F42.Z3Tree.Checks.O15_12823.chunk_checked : IGood ordOk3 12823 13079) (igood_trans (igood_of_all ordOk3 13079 256 Zimin.F42.Z3Tree.Checks.O15_13079.chunk_checked : IGood ordOk3 13079 13335) (igood_trans (igood_of_all ordOk3 13335 256 Zimin.F42.Z3Tree.Checks.O15_13335.chunk_checked : IGood ordOk3 13335 13591) (igood_trans (igood_of_all ordOk3 13591 256 Zimin.F42.Z3Tree.Checks.O15_13591.chunk_checked : IGood ordOk3 13591 13847) (igood_trans (igood_of_all ordOk3 13847 256 Zimin.F42.Z3Tree.Checks.O15_13847.chunk_checked : IGood ordOk3 13847 14103) (igood_trans (igood_of_all ordOk3 14103 256 Zimin.F42.Z3Tree.Checks.O15_14103.chunk_checked : IGood ordOk3 14103 14359) (igood_trans (igood_of_all ordOk3 14359 256 Zimin.F42.Z3Tree.Checks.O15_14359.chunk_checked : IGood ordOk3 14359 14615) (igood_trans (igood_of_all ordOk3 14615 256 Zimin.F42.Z3Tree.Checks.O15_14615.chunk_checked : IGood ordOk3 14615 14871) (igood_of_all ordOk3 14871 244 Zimin.F42.Z3Tree.Checks.O15_14871.chunk_checked : IGood ordOk3 14871 15115))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO15_0
