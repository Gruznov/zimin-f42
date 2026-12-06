import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N18_28897
import Zimin.F42.Z3Tree.Checks.N18_29025
import Zimin.F42.Z3Tree.Checks.N18_29153
import Zimin.F42.Z3Tree.Checks.N18_29281
import Zimin.F42.Z3Tree.Checks.N18_29409
import Zimin.F42.Z3Tree.Checks.N18_29537
import Zimin.F42.Z3Tree.Checks.N18_29665
import Zimin.F42.Z3Tree.Checks.N18_29793
import Zimin.F42.Z3Tree.Checks.N18_29921
import Zimin.F42.Z3Tree.Checks.N18_30049
import Zimin.F42.Z3Tree.Checks.N18_30177
import Zimin.F42.Z3Tree.Checks.N18_30305
import Zimin.F42.Z3Tree.Checks.N18_30433
import Zimin.F42.Z3Tree.Checks.N18_30561
import Zimin.F42.Z3Tree.Checks.N18_30689
import Zimin.F42.Z3Tree.Checks.N18_30817
import Zimin.F42.Z3Tree.Checks.N18_30945
import Zimin.F42.Z3Tree.Checks.N18_31073
import Zimin.F42.Z3Tree.Checks.N18_31201
import Zimin.F42.Z3Tree.Checks.N18_31329
import Zimin.F42.Z3Tree.Checks.N18_31457
import Zimin.F42.Z3Tree.Checks.N18_31585
import Zimin.F42.Z3Tree.Checks.N18_31713
import Zimin.F42.Z3Tree.Checks.N18_31841

/-!
# Full tree — segment `SegN18_0` (length 18): `node` on the IDs 28897 … 31968

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN18_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 28897 31969 :=
  good_trans (FullSem.good_of_checks303 28897 128 Zimin.F42.Z3Tree.Checks.N18_28897.chunk_checked : Good rows303 tails303 28897 29025) (good_trans (FullSem.good_of_checks303 29025 128 Zimin.F42.Z3Tree.Checks.N18_29025.chunk_checked : Good rows303 tails303 29025 29153) (good_trans (FullSem.good_of_checks303 29153 128 Zimin.F42.Z3Tree.Checks.N18_29153.chunk_checked : Good rows303 tails303 29153 29281) (good_trans (FullSem.good_of_checks303 29281 128 Zimin.F42.Z3Tree.Checks.N18_29281.chunk_checked : Good rows303 tails303 29281 29409) (good_trans (FullSem.good_of_checks303 29409 128 Zimin.F42.Z3Tree.Checks.N18_29409.chunk_checked : Good rows303 tails303 29409 29537) (good_trans (FullSem.good_of_checks303 29537 128 Zimin.F42.Z3Tree.Checks.N18_29537.chunk_checked : Good rows303 tails303 29537 29665) (good_trans (FullSem.good_of_checks303 29665 128 Zimin.F42.Z3Tree.Checks.N18_29665.chunk_checked : Good rows303 tails303 29665 29793) (good_trans (FullSem.good_of_checks303 29793 128 Zimin.F42.Z3Tree.Checks.N18_29793.chunk_checked : Good rows303 tails303 29793 29921) (good_trans (FullSem.good_of_checks303 29921 128 Zimin.F42.Z3Tree.Checks.N18_29921.chunk_checked : Good rows303 tails303 29921 30049) (good_trans (FullSem.good_of_checks303 30049 128 Zimin.F42.Z3Tree.Checks.N18_30049.chunk_checked : Good rows303 tails303 30049 30177) (good_trans (FullSem.good_of_checks303 30177 128 Zimin.F42.Z3Tree.Checks.N18_30177.chunk_checked : Good rows303 tails303 30177 30305) (good_trans (FullSem.good_of_checks303 30305 128 Zimin.F42.Z3Tree.Checks.N18_30305.chunk_checked : Good rows303 tails303 30305 30433) (good_trans (FullSem.good_of_checks303 30433 128 Zimin.F42.Z3Tree.Checks.N18_30433.chunk_checked : Good rows303 tails303 30433 30561) (good_trans (FullSem.good_of_checks303 30561 128 Zimin.F42.Z3Tree.Checks.N18_30561.chunk_checked : Good rows303 tails303 30561 30689) (good_trans (FullSem.good_of_checks303 30689 128 Zimin.F42.Z3Tree.Checks.N18_30689.chunk_checked : Good rows303 tails303 30689 30817) (good_trans (FullSem.good_of_checks303 30817 128 Zimin.F42.Z3Tree.Checks.N18_30817.chunk_checked : Good rows303 tails303 30817 30945) (good_trans (FullSem.good_of_checks303 30945 128 Zimin.F42.Z3Tree.Checks.N18_30945.chunk_checked : Good rows303 tails303 30945 31073) (good_trans (FullSem.good_of_checks303 31073 128 Zimin.F42.Z3Tree.Checks.N18_31073.chunk_checked : Good rows303 tails303 31073 31201) (good_trans (FullSem.good_of_checks303 31201 128 Zimin.F42.Z3Tree.Checks.N18_31201.chunk_checked : Good rows303 tails303 31201 31329) (good_trans (FullSem.good_of_checks303 31329 128 Zimin.F42.Z3Tree.Checks.N18_31329.chunk_checked : Good rows303 tails303 31329 31457) (good_trans (FullSem.good_of_checks303 31457 128 Zimin.F42.Z3Tree.Checks.N18_31457.chunk_checked : Good rows303 tails303 31457 31585) (good_trans (FullSem.good_of_checks303 31585 128 Zimin.F42.Z3Tree.Checks.N18_31585.chunk_checked : Good rows303 tails303 31585 31713) (good_trans (FullSem.good_of_checks303 31713 128 Zimin.F42.Z3Tree.Checks.N18_31713.chunk_checked : Good rows303 tails303 31713 31841) (FullSem.good_of_checks303 31841 128 Zimin.F42.Z3Tree.Checks.N18_31841.chunk_checked : Good rows303 tails303 31841 31969)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN18_0
