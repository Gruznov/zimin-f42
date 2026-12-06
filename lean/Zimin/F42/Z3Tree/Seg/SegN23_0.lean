import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N23_68187
import Zimin.F42.Z3Tree.Checks.N23_68315
import Zimin.F42.Z3Tree.Checks.N23_68443
import Zimin.F42.Z3Tree.Checks.N23_68571
import Zimin.F42.Z3Tree.Checks.N23_68699
import Zimin.F42.Z3Tree.Checks.N23_68827
import Zimin.F42.Z3Tree.Checks.N23_68955
import Zimin.F42.Z3Tree.Checks.N23_69083
import Zimin.F42.Z3Tree.Checks.N23_69211
import Zimin.F42.Z3Tree.Checks.N23_69339
import Zimin.F42.Z3Tree.Checks.N23_69467
import Zimin.F42.Z3Tree.Checks.N23_69595
import Zimin.F42.Z3Tree.Checks.N23_69723
import Zimin.F42.Z3Tree.Checks.N23_69851
import Zimin.F42.Z3Tree.Checks.N23_69979
import Zimin.F42.Z3Tree.Checks.N23_70107
import Zimin.F42.Z3Tree.Checks.N23_70235
import Zimin.F42.Z3Tree.Checks.N23_70363
import Zimin.F42.Z3Tree.Checks.N23_70491
import Zimin.F42.Z3Tree.Checks.N23_70619
import Zimin.F42.Z3Tree.Checks.N23_70747
import Zimin.F42.Z3Tree.Checks.N23_70875
import Zimin.F42.Z3Tree.Checks.N23_71003
import Zimin.F42.Z3Tree.Checks.N23_71131

/-!
# Full tree — segment `SegN23_0` (length 23): `node` on the IDs 68187 … 71258

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN23_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 68187 71259 :=
  good_trans (FullSem.good_of_checks303 68187 128 Zimin.F42.Z3Tree.Checks.N23_68187.chunk_checked : Good rows303 tails303 68187 68315) (good_trans (FullSem.good_of_checks303 68315 128 Zimin.F42.Z3Tree.Checks.N23_68315.chunk_checked : Good rows303 tails303 68315 68443) (good_trans (FullSem.good_of_checks303 68443 128 Zimin.F42.Z3Tree.Checks.N23_68443.chunk_checked : Good rows303 tails303 68443 68571) (good_trans (FullSem.good_of_checks303 68571 128 Zimin.F42.Z3Tree.Checks.N23_68571.chunk_checked : Good rows303 tails303 68571 68699) (good_trans (FullSem.good_of_checks303 68699 128 Zimin.F42.Z3Tree.Checks.N23_68699.chunk_checked : Good rows303 tails303 68699 68827) (good_trans (FullSem.good_of_checks303 68827 128 Zimin.F42.Z3Tree.Checks.N23_68827.chunk_checked : Good rows303 tails303 68827 68955) (good_trans (FullSem.good_of_checks303 68955 128 Zimin.F42.Z3Tree.Checks.N23_68955.chunk_checked : Good rows303 tails303 68955 69083) (good_trans (FullSem.good_of_checks303 69083 128 Zimin.F42.Z3Tree.Checks.N23_69083.chunk_checked : Good rows303 tails303 69083 69211) (good_trans (FullSem.good_of_checks303 69211 128 Zimin.F42.Z3Tree.Checks.N23_69211.chunk_checked : Good rows303 tails303 69211 69339) (good_trans (FullSem.good_of_checks303 69339 128 Zimin.F42.Z3Tree.Checks.N23_69339.chunk_checked : Good rows303 tails303 69339 69467) (good_trans (FullSem.good_of_checks303 69467 128 Zimin.F42.Z3Tree.Checks.N23_69467.chunk_checked : Good rows303 tails303 69467 69595) (good_trans (FullSem.good_of_checks303 69595 128 Zimin.F42.Z3Tree.Checks.N23_69595.chunk_checked : Good rows303 tails303 69595 69723) (good_trans (FullSem.good_of_checks303 69723 128 Zimin.F42.Z3Tree.Checks.N23_69723.chunk_checked : Good rows303 tails303 69723 69851) (good_trans (FullSem.good_of_checks303 69851 128 Zimin.F42.Z3Tree.Checks.N23_69851.chunk_checked : Good rows303 tails303 69851 69979) (good_trans (FullSem.good_of_checks303 69979 128 Zimin.F42.Z3Tree.Checks.N23_69979.chunk_checked : Good rows303 tails303 69979 70107) (good_trans (FullSem.good_of_checks303 70107 128 Zimin.F42.Z3Tree.Checks.N23_70107.chunk_checked : Good rows303 tails303 70107 70235) (good_trans (FullSem.good_of_checks303 70235 128 Zimin.F42.Z3Tree.Checks.N23_70235.chunk_checked : Good rows303 tails303 70235 70363) (good_trans (FullSem.good_of_checks303 70363 128 Zimin.F42.Z3Tree.Checks.N23_70363.chunk_checked : Good rows303 tails303 70363 70491) (good_trans (FullSem.good_of_checks303 70491 128 Zimin.F42.Z3Tree.Checks.N23_70491.chunk_checked : Good rows303 tails303 70491 70619) (good_trans (FullSem.good_of_checks303 70619 128 Zimin.F42.Z3Tree.Checks.N23_70619.chunk_checked : Good rows303 tails303 70619 70747) (good_trans (FullSem.good_of_checks303 70747 128 Zimin.F42.Z3Tree.Checks.N23_70747.chunk_checked : Good rows303 tails303 70747 70875) (good_trans (FullSem.good_of_checks303 70875 128 Zimin.F42.Z3Tree.Checks.N23_70875.chunk_checked : Good rows303 tails303 70875 71003) (good_trans (FullSem.good_of_checks303 71003 128 Zimin.F42.Z3Tree.Checks.N23_71003.chunk_checked : Good rows303 tails303 71003 71131) (FullSem.good_of_checks303 71131 128 Zimin.F42.Z3Tree.Checks.N23_71131.chunk_checked : Good rows303 tails303 71131 71259)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN23_0
