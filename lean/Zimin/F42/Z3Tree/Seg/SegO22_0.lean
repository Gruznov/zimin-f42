import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O22_62275
import Zimin.F42.Z3Tree.Checks.O22_62531
import Zimin.F42.Z3Tree.Checks.O22_62787
import Zimin.F42.Z3Tree.Checks.O22_63043
import Zimin.F42.Z3Tree.Checks.O22_63299
import Zimin.F42.Z3Tree.Checks.O22_63555
import Zimin.F42.Z3Tree.Checks.O22_63811
import Zimin.F42.Z3Tree.Checks.O22_64067
import Zimin.F42.Z3Tree.Checks.O22_64323
import Zimin.F42.Z3Tree.Checks.O22_64579
import Zimin.F42.Z3Tree.Checks.O22_64835
import Zimin.F42.Z3Tree.Checks.O22_65091
import Zimin.F42.Z3Tree.Checks.O22_65347
import Zimin.F42.Z3Tree.Checks.O22_65603
import Zimin.F42.Z3Tree.Checks.O22_65859
import Zimin.F42.Z3Tree.Checks.O22_66115
import Zimin.F42.Z3Tree.Checks.O22_66371
import Zimin.F42.Z3Tree.Checks.O22_66627
import Zimin.F42.Z3Tree.Checks.O22_66883
import Zimin.F42.Z3Tree.Checks.O22_67139
import Zimin.F42.Z3Tree.Checks.O22_67395
import Zimin.F42.Z3Tree.Checks.O22_67651
import Zimin.F42.Z3Tree.Checks.O22_67907
import Zimin.F42.Z3Tree.Checks.O22_68163

/-!
# Full tree — segment `SegO22_0` (length 22): `ordOk3` on the IDs 62275 … 68186

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO22_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 62275 68187 :=
  igood_trans (igood_of_all ordOk3 62275 256 Zimin.F42.Z3Tree.Checks.O22_62275.chunk_checked : IGood ordOk3 62275 62531) (igood_trans (igood_of_all ordOk3 62531 256 Zimin.F42.Z3Tree.Checks.O22_62531.chunk_checked : IGood ordOk3 62531 62787) (igood_trans (igood_of_all ordOk3 62787 256 Zimin.F42.Z3Tree.Checks.O22_62787.chunk_checked : IGood ordOk3 62787 63043) (igood_trans (igood_of_all ordOk3 63043 256 Zimin.F42.Z3Tree.Checks.O22_63043.chunk_checked : IGood ordOk3 63043 63299) (igood_trans (igood_of_all ordOk3 63299 256 Zimin.F42.Z3Tree.Checks.O22_63299.chunk_checked : IGood ordOk3 63299 63555) (igood_trans (igood_of_all ordOk3 63555 256 Zimin.F42.Z3Tree.Checks.O22_63555.chunk_checked : IGood ordOk3 63555 63811) (igood_trans (igood_of_all ordOk3 63811 256 Zimin.F42.Z3Tree.Checks.O22_63811.chunk_checked : IGood ordOk3 63811 64067) (igood_trans (igood_of_all ordOk3 64067 256 Zimin.F42.Z3Tree.Checks.O22_64067.chunk_checked : IGood ordOk3 64067 64323) (igood_trans (igood_of_all ordOk3 64323 256 Zimin.F42.Z3Tree.Checks.O22_64323.chunk_checked : IGood ordOk3 64323 64579) (igood_trans (igood_of_all ordOk3 64579 256 Zimin.F42.Z3Tree.Checks.O22_64579.chunk_checked : IGood ordOk3 64579 64835) (igood_trans (igood_of_all ordOk3 64835 256 Zimin.F42.Z3Tree.Checks.O22_64835.chunk_checked : IGood ordOk3 64835 65091) (igood_trans (igood_of_all ordOk3 65091 256 Zimin.F42.Z3Tree.Checks.O22_65091.chunk_checked : IGood ordOk3 65091 65347) (igood_trans (igood_of_all ordOk3 65347 256 Zimin.F42.Z3Tree.Checks.O22_65347.chunk_checked : IGood ordOk3 65347 65603) (igood_trans (igood_of_all ordOk3 65603 256 Zimin.F42.Z3Tree.Checks.O22_65603.chunk_checked : IGood ordOk3 65603 65859) (igood_trans (igood_of_all ordOk3 65859 256 Zimin.F42.Z3Tree.Checks.O22_65859.chunk_checked : IGood ordOk3 65859 66115) (igood_trans (igood_of_all ordOk3 66115 256 Zimin.F42.Z3Tree.Checks.O22_66115.chunk_checked : IGood ordOk3 66115 66371) (igood_trans (igood_of_all ordOk3 66371 256 Zimin.F42.Z3Tree.Checks.O22_66371.chunk_checked : IGood ordOk3 66371 66627) (igood_trans (igood_of_all ordOk3 66627 256 Zimin.F42.Z3Tree.Checks.O22_66627.chunk_checked : IGood ordOk3 66627 66883) (igood_trans (igood_of_all ordOk3 66883 256 Zimin.F42.Z3Tree.Checks.O22_66883.chunk_checked : IGood ordOk3 66883 67139) (igood_trans (igood_of_all ordOk3 67139 256 Zimin.F42.Z3Tree.Checks.O22_67139.chunk_checked : IGood ordOk3 67139 67395) (igood_trans (igood_of_all ordOk3 67395 256 Zimin.F42.Z3Tree.Checks.O22_67395.chunk_checked : IGood ordOk3 67395 67651) (igood_trans (igood_of_all ordOk3 67651 256 Zimin.F42.Z3Tree.Checks.O22_67651.chunk_checked : IGood ordOk3 67651 67907) (igood_trans (igood_of_all ordOk3 67907 256 Zimin.F42.Z3Tree.Checks.O22_67907.chunk_checked : IGood ordOk3 67907 68163) (igood_of_all ordOk3 68163 24 Zimin.F42.Z3Tree.Checks.O22_68163.chunk_checked : IGood ordOk3 68163 68187)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO22_0
