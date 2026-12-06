import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N20_49491
import Zimin.F42.Z3Tree.Checks.N20_49619
import Zimin.F42.Z3Tree.Checks.N20_49747
import Zimin.F42.Z3Tree.Checks.N20_49875
import Zimin.F42.Z3Tree.Checks.N20_50003
import Zimin.F42.Z3Tree.Checks.N20_50131
import Zimin.F42.Z3Tree.Checks.N20_50259
import Zimin.F42.Z3Tree.Checks.N20_50387
import Zimin.F42.Z3Tree.Checks.N20_50515
import Zimin.F42.Z3Tree.Checks.N20_50643
import Zimin.F42.Z3Tree.Checks.N20_50771
import Zimin.F42.Z3Tree.Checks.N20_50899
import Zimin.F42.Z3Tree.Checks.N20_51027
import Zimin.F42.Z3Tree.Checks.N20_51155
import Zimin.F42.Z3Tree.Checks.N20_51283
import Zimin.F42.Z3Tree.Checks.N20_51411
import Zimin.F42.Z3Tree.Checks.N20_51539
import Zimin.F42.Z3Tree.Checks.N20_51667
import Zimin.F42.Z3Tree.Checks.N20_51795
import Zimin.F42.Z3Tree.Checks.N20_51923
import Zimin.F42.Z3Tree.Checks.N20_52051
import Zimin.F42.Z3Tree.Checks.N20_52179
import Zimin.F42.Z3Tree.Checks.N20_52307
import Zimin.F42.Z3Tree.Checks.N20_52435

/-!
# Full tree — segment `SegN20_1` (length 20): `node` on the IDs 49491 … 52562

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN20_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 49491 52563 :=
  good_trans (FullSem.good_of_checks303 49491 128 Zimin.F42.Z3Tree.Checks.N20_49491.chunk_checked : Good rows303 tails303 49491 49619) (good_trans (FullSem.good_of_checks303 49619 128 Zimin.F42.Z3Tree.Checks.N20_49619.chunk_checked : Good rows303 tails303 49619 49747) (good_trans (FullSem.good_of_checks303 49747 128 Zimin.F42.Z3Tree.Checks.N20_49747.chunk_checked : Good rows303 tails303 49747 49875) (good_trans (FullSem.good_of_checks303 49875 128 Zimin.F42.Z3Tree.Checks.N20_49875.chunk_checked : Good rows303 tails303 49875 50003) (good_trans (FullSem.good_of_checks303 50003 128 Zimin.F42.Z3Tree.Checks.N20_50003.chunk_checked : Good rows303 tails303 50003 50131) (good_trans (FullSem.good_of_checks303 50131 128 Zimin.F42.Z3Tree.Checks.N20_50131.chunk_checked : Good rows303 tails303 50131 50259) (good_trans (FullSem.good_of_checks303 50259 128 Zimin.F42.Z3Tree.Checks.N20_50259.chunk_checked : Good rows303 tails303 50259 50387) (good_trans (FullSem.good_of_checks303 50387 128 Zimin.F42.Z3Tree.Checks.N20_50387.chunk_checked : Good rows303 tails303 50387 50515) (good_trans (FullSem.good_of_checks303 50515 128 Zimin.F42.Z3Tree.Checks.N20_50515.chunk_checked : Good rows303 tails303 50515 50643) (good_trans (FullSem.good_of_checks303 50643 128 Zimin.F42.Z3Tree.Checks.N20_50643.chunk_checked : Good rows303 tails303 50643 50771) (good_trans (FullSem.good_of_checks303 50771 128 Zimin.F42.Z3Tree.Checks.N20_50771.chunk_checked : Good rows303 tails303 50771 50899) (good_trans (FullSem.good_of_checks303 50899 128 Zimin.F42.Z3Tree.Checks.N20_50899.chunk_checked : Good rows303 tails303 50899 51027) (good_trans (FullSem.good_of_checks303 51027 128 Zimin.F42.Z3Tree.Checks.N20_51027.chunk_checked : Good rows303 tails303 51027 51155) (good_trans (FullSem.good_of_checks303 51155 128 Zimin.F42.Z3Tree.Checks.N20_51155.chunk_checked : Good rows303 tails303 51155 51283) (good_trans (FullSem.good_of_checks303 51283 128 Zimin.F42.Z3Tree.Checks.N20_51283.chunk_checked : Good rows303 tails303 51283 51411) (good_trans (FullSem.good_of_checks303 51411 128 Zimin.F42.Z3Tree.Checks.N20_51411.chunk_checked : Good rows303 tails303 51411 51539) (good_trans (FullSem.good_of_checks303 51539 128 Zimin.F42.Z3Tree.Checks.N20_51539.chunk_checked : Good rows303 tails303 51539 51667) (good_trans (FullSem.good_of_checks303 51667 128 Zimin.F42.Z3Tree.Checks.N20_51667.chunk_checked : Good rows303 tails303 51667 51795) (good_trans (FullSem.good_of_checks303 51795 128 Zimin.F42.Z3Tree.Checks.N20_51795.chunk_checked : Good rows303 tails303 51795 51923) (good_trans (FullSem.good_of_checks303 51923 128 Zimin.F42.Z3Tree.Checks.N20_51923.chunk_checked : Good rows303 tails303 51923 52051) (good_trans (FullSem.good_of_checks303 52051 128 Zimin.F42.Z3Tree.Checks.N20_52051.chunk_checked : Good rows303 tails303 52051 52179) (good_trans (FullSem.good_of_checks303 52179 128 Zimin.F42.Z3Tree.Checks.N20_52179.chunk_checked : Good rows303 tails303 52179 52307) (good_trans (FullSem.good_of_checks303 52307 128 Zimin.F42.Z3Tree.Checks.N20_52307.chunk_checked : Good rows303 tails303 52307 52435) (FullSem.good_of_checks303 52435 128 Zimin.F42.Z3Tree.Checks.N20_52435.chunk_checked : Good rows303 tails303 52435 52563)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN20_1
