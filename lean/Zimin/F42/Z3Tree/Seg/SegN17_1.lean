import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N17_24425
import Zimin.F42.Z3Tree.Checks.N17_24553
import Zimin.F42.Z3Tree.Checks.N17_24681
import Zimin.F42.Z3Tree.Checks.N17_24809
import Zimin.F42.Z3Tree.Checks.N17_24937
import Zimin.F42.Z3Tree.Checks.N17_25065
import Zimin.F42.Z3Tree.Checks.N17_25193
import Zimin.F42.Z3Tree.Checks.N17_25321
import Zimin.F42.Z3Tree.Checks.N17_25449
import Zimin.F42.Z3Tree.Checks.N17_25577
import Zimin.F42.Z3Tree.Checks.N17_25705
import Zimin.F42.Z3Tree.Checks.N17_25833
import Zimin.F42.Z3Tree.Checks.N17_25961
import Zimin.F42.Z3Tree.Checks.N17_26089
import Zimin.F42.Z3Tree.Checks.N17_26217
import Zimin.F42.Z3Tree.Checks.N17_26345
import Zimin.F42.Z3Tree.Checks.N17_26473
import Zimin.F42.Z3Tree.Checks.N17_26601
import Zimin.F42.Z3Tree.Checks.N17_26729
import Zimin.F42.Z3Tree.Checks.N17_26857
import Zimin.F42.Z3Tree.Checks.N17_26985
import Zimin.F42.Z3Tree.Checks.N17_27113
import Zimin.F42.Z3Tree.Checks.N17_27241
import Zimin.F42.Z3Tree.Checks.N17_27369

/-!
# Full tree — segment `SegN17_1` (length 17): `node` on the IDs 24425 … 27496

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN17_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 24425 27497 :=
  good_trans (FullSem.good_of_checks303 24425 128 Zimin.F42.Z3Tree.Checks.N17_24425.chunk_checked : Good rows303 tails303 24425 24553) (good_trans (FullSem.good_of_checks303 24553 128 Zimin.F42.Z3Tree.Checks.N17_24553.chunk_checked : Good rows303 tails303 24553 24681) (good_trans (FullSem.good_of_checks303 24681 128 Zimin.F42.Z3Tree.Checks.N17_24681.chunk_checked : Good rows303 tails303 24681 24809) (good_trans (FullSem.good_of_checks303 24809 128 Zimin.F42.Z3Tree.Checks.N17_24809.chunk_checked : Good rows303 tails303 24809 24937) (good_trans (FullSem.good_of_checks303 24937 128 Zimin.F42.Z3Tree.Checks.N17_24937.chunk_checked : Good rows303 tails303 24937 25065) (good_trans (FullSem.good_of_checks303 25065 128 Zimin.F42.Z3Tree.Checks.N17_25065.chunk_checked : Good rows303 tails303 25065 25193) (good_trans (FullSem.good_of_checks303 25193 128 Zimin.F42.Z3Tree.Checks.N17_25193.chunk_checked : Good rows303 tails303 25193 25321) (good_trans (FullSem.good_of_checks303 25321 128 Zimin.F42.Z3Tree.Checks.N17_25321.chunk_checked : Good rows303 tails303 25321 25449) (good_trans (FullSem.good_of_checks303 25449 128 Zimin.F42.Z3Tree.Checks.N17_25449.chunk_checked : Good rows303 tails303 25449 25577) (good_trans (FullSem.good_of_checks303 25577 128 Zimin.F42.Z3Tree.Checks.N17_25577.chunk_checked : Good rows303 tails303 25577 25705) (good_trans (FullSem.good_of_checks303 25705 128 Zimin.F42.Z3Tree.Checks.N17_25705.chunk_checked : Good rows303 tails303 25705 25833) (good_trans (FullSem.good_of_checks303 25833 128 Zimin.F42.Z3Tree.Checks.N17_25833.chunk_checked : Good rows303 tails303 25833 25961) (good_trans (FullSem.good_of_checks303 25961 128 Zimin.F42.Z3Tree.Checks.N17_25961.chunk_checked : Good rows303 tails303 25961 26089) (good_trans (FullSem.good_of_checks303 26089 128 Zimin.F42.Z3Tree.Checks.N17_26089.chunk_checked : Good rows303 tails303 26089 26217) (good_trans (FullSem.good_of_checks303 26217 128 Zimin.F42.Z3Tree.Checks.N17_26217.chunk_checked : Good rows303 tails303 26217 26345) (good_trans (FullSem.good_of_checks303 26345 128 Zimin.F42.Z3Tree.Checks.N17_26345.chunk_checked : Good rows303 tails303 26345 26473) (good_trans (FullSem.good_of_checks303 26473 128 Zimin.F42.Z3Tree.Checks.N17_26473.chunk_checked : Good rows303 tails303 26473 26601) (good_trans (FullSem.good_of_checks303 26601 128 Zimin.F42.Z3Tree.Checks.N17_26601.chunk_checked : Good rows303 tails303 26601 26729) (good_trans (FullSem.good_of_checks303 26729 128 Zimin.F42.Z3Tree.Checks.N17_26729.chunk_checked : Good rows303 tails303 26729 26857) (good_trans (FullSem.good_of_checks303 26857 128 Zimin.F42.Z3Tree.Checks.N17_26857.chunk_checked : Good rows303 tails303 26857 26985) (good_trans (FullSem.good_of_checks303 26985 128 Zimin.F42.Z3Tree.Checks.N17_26985.chunk_checked : Good rows303 tails303 26985 27113) (good_trans (FullSem.good_of_checks303 27113 128 Zimin.F42.Z3Tree.Checks.N17_27113.chunk_checked : Good rows303 tails303 27113 27241) (good_trans (FullSem.good_of_checks303 27241 128 Zimin.F42.Z3Tree.Checks.N17_27241.chunk_checked : Good rows303 tails303 27241 27369) (FullSem.good_of_checks303 27369 128 Zimin.F42.Z3Tree.Checks.N17_27369.chunk_checked : Good rows303 tails303 27369 27497)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN17_1
