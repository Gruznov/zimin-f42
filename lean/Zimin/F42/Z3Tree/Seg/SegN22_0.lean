import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N22_62275
import Zimin.F42.Z3Tree.Checks.N22_62403
import Zimin.F42.Z3Tree.Checks.N22_62531
import Zimin.F42.Z3Tree.Checks.N22_62659
import Zimin.F42.Z3Tree.Checks.N22_62787
import Zimin.F42.Z3Tree.Checks.N22_62915
import Zimin.F42.Z3Tree.Checks.N22_63043
import Zimin.F42.Z3Tree.Checks.N22_63171
import Zimin.F42.Z3Tree.Checks.N22_63299
import Zimin.F42.Z3Tree.Checks.N22_63427
import Zimin.F42.Z3Tree.Checks.N22_63555
import Zimin.F42.Z3Tree.Checks.N22_63683
import Zimin.F42.Z3Tree.Checks.N22_63811
import Zimin.F42.Z3Tree.Checks.N22_63939
import Zimin.F42.Z3Tree.Checks.N22_64067
import Zimin.F42.Z3Tree.Checks.N22_64195
import Zimin.F42.Z3Tree.Checks.N22_64323
import Zimin.F42.Z3Tree.Checks.N22_64451
import Zimin.F42.Z3Tree.Checks.N22_64579
import Zimin.F42.Z3Tree.Checks.N22_64707
import Zimin.F42.Z3Tree.Checks.N22_64835
import Zimin.F42.Z3Tree.Checks.N22_64963
import Zimin.F42.Z3Tree.Checks.N22_65091
import Zimin.F42.Z3Tree.Checks.N22_65219

/-!
# Full tree — segment `SegN22_0` (length 22): `node` on the IDs 62275 … 65346

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN22_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 62275 65347 :=
  good_trans (FullSem.good_of_checks303 62275 128 Zimin.F42.Z3Tree.Checks.N22_62275.chunk_checked : Good rows303 tails303 62275 62403) (good_trans (FullSem.good_of_checks303 62403 128 Zimin.F42.Z3Tree.Checks.N22_62403.chunk_checked : Good rows303 tails303 62403 62531) (good_trans (FullSem.good_of_checks303 62531 128 Zimin.F42.Z3Tree.Checks.N22_62531.chunk_checked : Good rows303 tails303 62531 62659) (good_trans (FullSem.good_of_checks303 62659 128 Zimin.F42.Z3Tree.Checks.N22_62659.chunk_checked : Good rows303 tails303 62659 62787) (good_trans (FullSem.good_of_checks303 62787 128 Zimin.F42.Z3Tree.Checks.N22_62787.chunk_checked : Good rows303 tails303 62787 62915) (good_trans (FullSem.good_of_checks303 62915 128 Zimin.F42.Z3Tree.Checks.N22_62915.chunk_checked : Good rows303 tails303 62915 63043) (good_trans (FullSem.good_of_checks303 63043 128 Zimin.F42.Z3Tree.Checks.N22_63043.chunk_checked : Good rows303 tails303 63043 63171) (good_trans (FullSem.good_of_checks303 63171 128 Zimin.F42.Z3Tree.Checks.N22_63171.chunk_checked : Good rows303 tails303 63171 63299) (good_trans (FullSem.good_of_checks303 63299 128 Zimin.F42.Z3Tree.Checks.N22_63299.chunk_checked : Good rows303 tails303 63299 63427) (good_trans (FullSem.good_of_checks303 63427 128 Zimin.F42.Z3Tree.Checks.N22_63427.chunk_checked : Good rows303 tails303 63427 63555) (good_trans (FullSem.good_of_checks303 63555 128 Zimin.F42.Z3Tree.Checks.N22_63555.chunk_checked : Good rows303 tails303 63555 63683) (good_trans (FullSem.good_of_checks303 63683 128 Zimin.F42.Z3Tree.Checks.N22_63683.chunk_checked : Good rows303 tails303 63683 63811) (good_trans (FullSem.good_of_checks303 63811 128 Zimin.F42.Z3Tree.Checks.N22_63811.chunk_checked : Good rows303 tails303 63811 63939) (good_trans (FullSem.good_of_checks303 63939 128 Zimin.F42.Z3Tree.Checks.N22_63939.chunk_checked : Good rows303 tails303 63939 64067) (good_trans (FullSem.good_of_checks303 64067 128 Zimin.F42.Z3Tree.Checks.N22_64067.chunk_checked : Good rows303 tails303 64067 64195) (good_trans (FullSem.good_of_checks303 64195 128 Zimin.F42.Z3Tree.Checks.N22_64195.chunk_checked : Good rows303 tails303 64195 64323) (good_trans (FullSem.good_of_checks303 64323 128 Zimin.F42.Z3Tree.Checks.N22_64323.chunk_checked : Good rows303 tails303 64323 64451) (good_trans (FullSem.good_of_checks303 64451 128 Zimin.F42.Z3Tree.Checks.N22_64451.chunk_checked : Good rows303 tails303 64451 64579) (good_trans (FullSem.good_of_checks303 64579 128 Zimin.F42.Z3Tree.Checks.N22_64579.chunk_checked : Good rows303 tails303 64579 64707) (good_trans (FullSem.good_of_checks303 64707 128 Zimin.F42.Z3Tree.Checks.N22_64707.chunk_checked : Good rows303 tails303 64707 64835) (good_trans (FullSem.good_of_checks303 64835 128 Zimin.F42.Z3Tree.Checks.N22_64835.chunk_checked : Good rows303 tails303 64835 64963) (good_trans (FullSem.good_of_checks303 64963 128 Zimin.F42.Z3Tree.Checks.N22_64963.chunk_checked : Good rows303 tails303 64963 65091) (good_trans (FullSem.good_of_checks303 65091 128 Zimin.F42.Z3Tree.Checks.N22_65091.chunk_checked : Good rows303 tails303 65091 65219) (FullSem.good_of_checks303 65219 128 Zimin.F42.Z3Tree.Checks.N22_65219.chunk_checked : Good rows303 tails303 65219 65347)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN22_0
