import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Node24
import Zimin.F42.Z3Tree.Checks.N24_72519
import Zimin.F42.Z3Tree.Checks.N24_72647
import Zimin.F42.Z3Tree.Checks.N24_72775
import Zimin.F42.Z3Tree.Checks.N24_72903
import Zimin.F42.Z3Tree.Checks.N24_73031
import Zimin.F42.Z3Tree.Checks.N24_73159
import Zimin.F42.Z3Tree.Checks.N24_73287
import Zimin.F42.Z3Tree.Checks.N24_73415
import Zimin.F42.Z3Tree.Checks.N24_73543
import Zimin.F42.Z3Tree.Checks.N24_73671
import Zimin.F42.Z3Tree.Checks.N24_73799
import Zimin.F42.Z3Tree.Checks.N24_73927
import Zimin.F42.Z3Tree.Checks.N24_74055
import Zimin.F42.Z3Tree.Checks.N24_74183
import Zimin.F42.Z3Tree.Checks.N24_74311
import Zimin.F42.Z3Tree.Checks.N24_74439
import Zimin.F42.Z3Tree.Checks.N24_74567
import Zimin.F42.Z3Tree.Checks.N24_74695
import Zimin.F42.Z3Tree.Checks.N24_74823
import Zimin.F42.Z3Tree.Checks.N24_74951

/-!
# Full tree — segment `SegN24_0` (length 24): `node` on the IDs 72391 … 75036

The interval of 20 check modules and `Node24`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN24_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 72391 75037 :=
  good_trans (FullSem.good_of_checks303 72391 128 Zimin.F42.Z3Full.Checks.Node24.chunk_checked : Good rows303 tails303 72391 72519) (good_trans (FullSem.good_of_checks303 72519 128 Zimin.F42.Z3Tree.Checks.N24_72519.chunk_checked : Good rows303 tails303 72519 72647) (good_trans (FullSem.good_of_checks303 72647 128 Zimin.F42.Z3Tree.Checks.N24_72647.chunk_checked : Good rows303 tails303 72647 72775) (good_trans (FullSem.good_of_checks303 72775 128 Zimin.F42.Z3Tree.Checks.N24_72775.chunk_checked : Good rows303 tails303 72775 72903) (good_trans (FullSem.good_of_checks303 72903 128 Zimin.F42.Z3Tree.Checks.N24_72903.chunk_checked : Good rows303 tails303 72903 73031) (good_trans (FullSem.good_of_checks303 73031 128 Zimin.F42.Z3Tree.Checks.N24_73031.chunk_checked : Good rows303 tails303 73031 73159) (good_trans (FullSem.good_of_checks303 73159 128 Zimin.F42.Z3Tree.Checks.N24_73159.chunk_checked : Good rows303 tails303 73159 73287) (good_trans (FullSem.good_of_checks303 73287 128 Zimin.F42.Z3Tree.Checks.N24_73287.chunk_checked : Good rows303 tails303 73287 73415) (good_trans (FullSem.good_of_checks303 73415 128 Zimin.F42.Z3Tree.Checks.N24_73415.chunk_checked : Good rows303 tails303 73415 73543) (good_trans (FullSem.good_of_checks303 73543 128 Zimin.F42.Z3Tree.Checks.N24_73543.chunk_checked : Good rows303 tails303 73543 73671) (good_trans (FullSem.good_of_checks303 73671 128 Zimin.F42.Z3Tree.Checks.N24_73671.chunk_checked : Good rows303 tails303 73671 73799) (good_trans (FullSem.good_of_checks303 73799 128 Zimin.F42.Z3Tree.Checks.N24_73799.chunk_checked : Good rows303 tails303 73799 73927) (good_trans (FullSem.good_of_checks303 73927 128 Zimin.F42.Z3Tree.Checks.N24_73927.chunk_checked : Good rows303 tails303 73927 74055) (good_trans (FullSem.good_of_checks303 74055 128 Zimin.F42.Z3Tree.Checks.N24_74055.chunk_checked : Good rows303 tails303 74055 74183) (good_trans (FullSem.good_of_checks303 74183 128 Zimin.F42.Z3Tree.Checks.N24_74183.chunk_checked : Good rows303 tails303 74183 74311) (good_trans (FullSem.good_of_checks303 74311 128 Zimin.F42.Z3Tree.Checks.N24_74311.chunk_checked : Good rows303 tails303 74311 74439) (good_trans (FullSem.good_of_checks303 74439 128 Zimin.F42.Z3Tree.Checks.N24_74439.chunk_checked : Good rows303 tails303 74439 74567) (good_trans (FullSem.good_of_checks303 74567 128 Zimin.F42.Z3Tree.Checks.N24_74567.chunk_checked : Good rows303 tails303 74567 74695) (good_trans (FullSem.good_of_checks303 74695 128 Zimin.F42.Z3Tree.Checks.N24_74695.chunk_checked : Good rows303 tails303 74695 74823) (good_trans (FullSem.good_of_checks303 74823 128 Zimin.F42.Z3Tree.Checks.N24_74823.chunk_checked : Good rows303 tails303 74823 74951) (FullSem.good_of_checks303 74951 86 Zimin.F42.Z3Tree.Checks.N24_74951.chunk_checked : Good rows303 tails303 74951 75037))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN24_0
