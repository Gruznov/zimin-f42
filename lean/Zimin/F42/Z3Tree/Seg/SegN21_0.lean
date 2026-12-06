import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N21_54811
import Zimin.F42.Z3Tree.Checks.N21_54939
import Zimin.F42.Z3Tree.Checks.N21_55067
import Zimin.F42.Z3Tree.Checks.N21_55195
import Zimin.F42.Z3Tree.Checks.N21_55323
import Zimin.F42.Z3Tree.Checks.N21_55451
import Zimin.F42.Z3Tree.Checks.N21_55579
import Zimin.F42.Z3Tree.Checks.N21_55707
import Zimin.F42.Z3Tree.Checks.N21_55835
import Zimin.F42.Z3Tree.Checks.N21_55963
import Zimin.F42.Z3Tree.Checks.N21_56091
import Zimin.F42.Z3Tree.Checks.N21_56219
import Zimin.F42.Z3Tree.Checks.N21_56347
import Zimin.F42.Z3Tree.Checks.N21_56475
import Zimin.F42.Z3Tree.Checks.N21_56603
import Zimin.F42.Z3Tree.Checks.N21_56731
import Zimin.F42.Z3Tree.Checks.N21_56859
import Zimin.F42.Z3Tree.Checks.N21_56987
import Zimin.F42.Z3Tree.Checks.N21_57115
import Zimin.F42.Z3Tree.Checks.N21_57243
import Zimin.F42.Z3Tree.Checks.N21_57371
import Zimin.F42.Z3Tree.Checks.N21_57499
import Zimin.F42.Z3Tree.Checks.N21_57627
import Zimin.F42.Z3Tree.Checks.N21_57755

/-!
# Full tree — segment `SegN21_0` (length 21): `node` on the IDs 54811 … 57882

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN21_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 54811 57883 :=
  good_trans (FullSem.good_of_checks303 54811 128 Zimin.F42.Z3Tree.Checks.N21_54811.chunk_checked : Good rows303 tails303 54811 54939) (good_trans (FullSem.good_of_checks303 54939 128 Zimin.F42.Z3Tree.Checks.N21_54939.chunk_checked : Good rows303 tails303 54939 55067) (good_trans (FullSem.good_of_checks303 55067 128 Zimin.F42.Z3Tree.Checks.N21_55067.chunk_checked : Good rows303 tails303 55067 55195) (good_trans (FullSem.good_of_checks303 55195 128 Zimin.F42.Z3Tree.Checks.N21_55195.chunk_checked : Good rows303 tails303 55195 55323) (good_trans (FullSem.good_of_checks303 55323 128 Zimin.F42.Z3Tree.Checks.N21_55323.chunk_checked : Good rows303 tails303 55323 55451) (good_trans (FullSem.good_of_checks303 55451 128 Zimin.F42.Z3Tree.Checks.N21_55451.chunk_checked : Good rows303 tails303 55451 55579) (good_trans (FullSem.good_of_checks303 55579 128 Zimin.F42.Z3Tree.Checks.N21_55579.chunk_checked : Good rows303 tails303 55579 55707) (good_trans (FullSem.good_of_checks303 55707 128 Zimin.F42.Z3Tree.Checks.N21_55707.chunk_checked : Good rows303 tails303 55707 55835) (good_trans (FullSem.good_of_checks303 55835 128 Zimin.F42.Z3Tree.Checks.N21_55835.chunk_checked : Good rows303 tails303 55835 55963) (good_trans (FullSem.good_of_checks303 55963 128 Zimin.F42.Z3Tree.Checks.N21_55963.chunk_checked : Good rows303 tails303 55963 56091) (good_trans (FullSem.good_of_checks303 56091 128 Zimin.F42.Z3Tree.Checks.N21_56091.chunk_checked : Good rows303 tails303 56091 56219) (good_trans (FullSem.good_of_checks303 56219 128 Zimin.F42.Z3Tree.Checks.N21_56219.chunk_checked : Good rows303 tails303 56219 56347) (good_trans (FullSem.good_of_checks303 56347 128 Zimin.F42.Z3Tree.Checks.N21_56347.chunk_checked : Good rows303 tails303 56347 56475) (good_trans (FullSem.good_of_checks303 56475 128 Zimin.F42.Z3Tree.Checks.N21_56475.chunk_checked : Good rows303 tails303 56475 56603) (good_trans (FullSem.good_of_checks303 56603 128 Zimin.F42.Z3Tree.Checks.N21_56603.chunk_checked : Good rows303 tails303 56603 56731) (good_trans (FullSem.good_of_checks303 56731 128 Zimin.F42.Z3Tree.Checks.N21_56731.chunk_checked : Good rows303 tails303 56731 56859) (good_trans (FullSem.good_of_checks303 56859 128 Zimin.F42.Z3Tree.Checks.N21_56859.chunk_checked : Good rows303 tails303 56859 56987) (good_trans (FullSem.good_of_checks303 56987 128 Zimin.F42.Z3Tree.Checks.N21_56987.chunk_checked : Good rows303 tails303 56987 57115) (good_trans (FullSem.good_of_checks303 57115 128 Zimin.F42.Z3Tree.Checks.N21_57115.chunk_checked : Good rows303 tails303 57115 57243) (good_trans (FullSem.good_of_checks303 57243 128 Zimin.F42.Z3Tree.Checks.N21_57243.chunk_checked : Good rows303 tails303 57243 57371) (good_trans (FullSem.good_of_checks303 57371 128 Zimin.F42.Z3Tree.Checks.N21_57371.chunk_checked : Good rows303 tails303 57371 57499) (good_trans (FullSem.good_of_checks303 57499 128 Zimin.F42.Z3Tree.Checks.N21_57499.chunk_checked : Good rows303 tails303 57499 57627) (good_trans (FullSem.good_of_checks303 57627 128 Zimin.F42.Z3Tree.Checks.N21_57627.chunk_checked : Good rows303 tails303 57627 57755) (FullSem.good_of_checks303 57755 128 Zimin.F42.Z3Tree.Checks.N21_57755.chunk_checked : Good rows303 tails303 57755 57883)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN21_0
