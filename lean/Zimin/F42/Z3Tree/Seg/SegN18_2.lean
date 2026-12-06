import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N18_35041
import Zimin.F42.Z3Tree.Checks.N18_35169
import Zimin.F42.Z3Tree.Checks.N18_35297
import Zimin.F42.Z3Tree.Checks.N18_35425
import Zimin.F42.Z3Tree.Checks.N18_35553
import Zimin.F42.Z3Tree.Checks.N18_35681
import Zimin.F42.Z3Tree.Checks.N18_35809
import Zimin.F42.Z3Tree.Checks.N18_35937
import Zimin.F42.Z3Tree.Checks.N18_36065
import Zimin.F42.Z3Tree.Checks.N18_36193
import Zimin.F42.Z3Tree.Checks.N18_36321
import Zimin.F42.Z3Tree.Checks.N18_36449
import Zimin.F42.Z3Tree.Checks.N18_36577
import Zimin.F42.Z3Tree.Checks.N18_36705
import Zimin.F42.Z3Tree.Checks.N18_36833
import Zimin.F42.Z3Tree.Checks.N18_36961
import Zimin.F42.Z3Tree.Checks.N18_37089
import Zimin.F42.Z3Tree.Checks.N18_37217
import Zimin.F42.Z3Tree.Checks.N18_37345

/-!
# Full tree — segment `SegN18_2` (length 18): `node` on the IDs 35041 … 37410

The interval of 19 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN18_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 35041 37411 :=
  good_trans (FullSem.good_of_checks303 35041 128 Zimin.F42.Z3Tree.Checks.N18_35041.chunk_checked : Good rows303 tails303 35041 35169) (good_trans (FullSem.good_of_checks303 35169 128 Zimin.F42.Z3Tree.Checks.N18_35169.chunk_checked : Good rows303 tails303 35169 35297) (good_trans (FullSem.good_of_checks303 35297 128 Zimin.F42.Z3Tree.Checks.N18_35297.chunk_checked : Good rows303 tails303 35297 35425) (good_trans (FullSem.good_of_checks303 35425 128 Zimin.F42.Z3Tree.Checks.N18_35425.chunk_checked : Good rows303 tails303 35425 35553) (good_trans (FullSem.good_of_checks303 35553 128 Zimin.F42.Z3Tree.Checks.N18_35553.chunk_checked : Good rows303 tails303 35553 35681) (good_trans (FullSem.good_of_checks303 35681 128 Zimin.F42.Z3Tree.Checks.N18_35681.chunk_checked : Good rows303 tails303 35681 35809) (good_trans (FullSem.good_of_checks303 35809 128 Zimin.F42.Z3Tree.Checks.N18_35809.chunk_checked : Good rows303 tails303 35809 35937) (good_trans (FullSem.good_of_checks303 35937 128 Zimin.F42.Z3Tree.Checks.N18_35937.chunk_checked : Good rows303 tails303 35937 36065) (good_trans (FullSem.good_of_checks303 36065 128 Zimin.F42.Z3Tree.Checks.N18_36065.chunk_checked : Good rows303 tails303 36065 36193) (good_trans (FullSem.good_of_checks303 36193 128 Zimin.F42.Z3Tree.Checks.N18_36193.chunk_checked : Good rows303 tails303 36193 36321) (good_trans (FullSem.good_of_checks303 36321 128 Zimin.F42.Z3Tree.Checks.N18_36321.chunk_checked : Good rows303 tails303 36321 36449) (good_trans (FullSem.good_of_checks303 36449 128 Zimin.F42.Z3Tree.Checks.N18_36449.chunk_checked : Good rows303 tails303 36449 36577) (good_trans (FullSem.good_of_checks303 36577 128 Zimin.F42.Z3Tree.Checks.N18_36577.chunk_checked : Good rows303 tails303 36577 36705) (good_trans (FullSem.good_of_checks303 36705 128 Zimin.F42.Z3Tree.Checks.N18_36705.chunk_checked : Good rows303 tails303 36705 36833) (good_trans (FullSem.good_of_checks303 36833 128 Zimin.F42.Z3Tree.Checks.N18_36833.chunk_checked : Good rows303 tails303 36833 36961) (good_trans (FullSem.good_of_checks303 36961 128 Zimin.F42.Z3Tree.Checks.N18_36961.chunk_checked : Good rows303 tails303 36961 37089) (good_trans (FullSem.good_of_checks303 37089 128 Zimin.F42.Z3Tree.Checks.N18_37089.chunk_checked : Good rows303 tails303 37089 37217) (good_trans (FullSem.good_of_checks303 37217 128 Zimin.F42.Z3Tree.Checks.N18_37217.chunk_checked : Good rows303 tails303 37217 37345) (FullSem.good_of_checks303 37345 66 Zimin.F42.Z3Tree.Checks.N18_37345.chunk_checked : Good rows303 tails303 37345 37411))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN18_2
