import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N21_60955
import Zimin.F42.Z3Tree.Checks.N21_61083
import Zimin.F42.Z3Tree.Checks.N21_61211
import Zimin.F42.Z3Tree.Checks.N21_61339
import Zimin.F42.Z3Tree.Checks.N21_61467
import Zimin.F42.Z3Tree.Checks.N21_61595
import Zimin.F42.Z3Tree.Checks.N21_61723
import Zimin.F42.Z3Tree.Checks.N21_61851
import Zimin.F42.Z3Tree.Checks.N21_61979
import Zimin.F42.Z3Tree.Checks.N21_62107
import Zimin.F42.Z3Tree.Checks.N21_62235

/-!
# Full tree — segment `SegN21_2` (length 21): `node` on the IDs 60955 … 62274

The interval of 11 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN21_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 60955 62275 :=
  good_trans (FullSem.good_of_checks303 60955 128 Zimin.F42.Z3Tree.Checks.N21_60955.chunk_checked : Good rows303 tails303 60955 61083) (good_trans (FullSem.good_of_checks303 61083 128 Zimin.F42.Z3Tree.Checks.N21_61083.chunk_checked : Good rows303 tails303 61083 61211) (good_trans (FullSem.good_of_checks303 61211 128 Zimin.F42.Z3Tree.Checks.N21_61211.chunk_checked : Good rows303 tails303 61211 61339) (good_trans (FullSem.good_of_checks303 61339 128 Zimin.F42.Z3Tree.Checks.N21_61339.chunk_checked : Good rows303 tails303 61339 61467) (good_trans (FullSem.good_of_checks303 61467 128 Zimin.F42.Z3Tree.Checks.N21_61467.chunk_checked : Good rows303 tails303 61467 61595) (good_trans (FullSem.good_of_checks303 61595 128 Zimin.F42.Z3Tree.Checks.N21_61595.chunk_checked : Good rows303 tails303 61595 61723) (good_trans (FullSem.good_of_checks303 61723 128 Zimin.F42.Z3Tree.Checks.N21_61723.chunk_checked : Good rows303 tails303 61723 61851) (good_trans (FullSem.good_of_checks303 61851 128 Zimin.F42.Z3Tree.Checks.N21_61851.chunk_checked : Good rows303 tails303 61851 61979) (good_trans (FullSem.good_of_checks303 61979 128 Zimin.F42.Z3Tree.Checks.N21_61979.chunk_checked : Good rows303 tails303 61979 62107) (good_trans (FullSem.good_of_checks303 62107 128 Zimin.F42.Z3Tree.Checks.N21_62107.chunk_checked : Good rows303 tails303 62107 62235) (FullSem.good_of_checks303 62235 40 Zimin.F42.Z3Tree.Checks.N21_62235.chunk_checked : Good rows303 tails303 62235 62275))))))))))
end Zimin.F42.Z3Tree.Seg.SegN21_2
