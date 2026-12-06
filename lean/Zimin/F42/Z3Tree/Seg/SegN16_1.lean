import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N16_18315
import Zimin.F42.Z3Tree.Checks.N16_18443
import Zimin.F42.Z3Tree.Checks.N16_18571
import Zimin.F42.Z3Tree.Checks.N16_18699
import Zimin.F42.Z3Tree.Checks.N16_18827
import Zimin.F42.Z3Tree.Checks.N16_18955
import Zimin.F42.Z3Tree.Checks.N16_19083
import Zimin.F42.Z3Tree.Checks.N16_19211
import Zimin.F42.Z3Tree.Checks.N16_19339
import Zimin.F42.Z3Tree.Checks.N16_19467
import Zimin.F42.Z3Tree.Checks.N16_19595
import Zimin.F42.Z3Tree.Checks.N16_19723
import Zimin.F42.Z3Tree.Checks.N16_19851
import Zimin.F42.Z3Tree.Checks.N16_19979
import Zimin.F42.Z3Tree.Checks.N16_20107
import Zimin.F42.Z3Tree.Checks.N16_20235
import Zimin.F42.Z3Tree.Checks.N16_20363
import Zimin.F42.Z3Tree.Checks.N16_20491
import Zimin.F42.Z3Tree.Checks.N16_20619
import Zimin.F42.Z3Tree.Checks.N16_20747
import Zimin.F42.Z3Tree.Checks.N16_20875
import Zimin.F42.Z3Tree.Checks.N16_21003
import Zimin.F42.Z3Tree.Checks.N16_21131
import Zimin.F42.Z3Tree.Checks.N16_21259

/-!
# Full tree — segment `SegN16_1` (length 16): `node` on the IDs 18315 … 21352

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN16_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 18315 21353 :=
  good_trans (FullSem.good_of_checks303 18315 128 Zimin.F42.Z3Tree.Checks.N16_18315.chunk_checked : Good rows303 tails303 18315 18443) (good_trans (FullSem.good_of_checks303 18443 128 Zimin.F42.Z3Tree.Checks.N16_18443.chunk_checked : Good rows303 tails303 18443 18571) (good_trans (FullSem.good_of_checks303 18571 128 Zimin.F42.Z3Tree.Checks.N16_18571.chunk_checked : Good rows303 tails303 18571 18699) (good_trans (FullSem.good_of_checks303 18699 128 Zimin.F42.Z3Tree.Checks.N16_18699.chunk_checked : Good rows303 tails303 18699 18827) (good_trans (FullSem.good_of_checks303 18827 128 Zimin.F42.Z3Tree.Checks.N16_18827.chunk_checked : Good rows303 tails303 18827 18955) (good_trans (FullSem.good_of_checks303 18955 128 Zimin.F42.Z3Tree.Checks.N16_18955.chunk_checked : Good rows303 tails303 18955 19083) (good_trans (FullSem.good_of_checks303 19083 128 Zimin.F42.Z3Tree.Checks.N16_19083.chunk_checked : Good rows303 tails303 19083 19211) (good_trans (FullSem.good_of_checks303 19211 128 Zimin.F42.Z3Tree.Checks.N16_19211.chunk_checked : Good rows303 tails303 19211 19339) (good_trans (FullSem.good_of_checks303 19339 128 Zimin.F42.Z3Tree.Checks.N16_19339.chunk_checked : Good rows303 tails303 19339 19467) (good_trans (FullSem.good_of_checks303 19467 128 Zimin.F42.Z3Tree.Checks.N16_19467.chunk_checked : Good rows303 tails303 19467 19595) (good_trans (FullSem.good_of_checks303 19595 128 Zimin.F42.Z3Tree.Checks.N16_19595.chunk_checked : Good rows303 tails303 19595 19723) (good_trans (FullSem.good_of_checks303 19723 128 Zimin.F42.Z3Tree.Checks.N16_19723.chunk_checked : Good rows303 tails303 19723 19851) (good_trans (FullSem.good_of_checks303 19851 128 Zimin.F42.Z3Tree.Checks.N16_19851.chunk_checked : Good rows303 tails303 19851 19979) (good_trans (FullSem.good_of_checks303 19979 128 Zimin.F42.Z3Tree.Checks.N16_19979.chunk_checked : Good rows303 tails303 19979 20107) (good_trans (FullSem.good_of_checks303 20107 128 Zimin.F42.Z3Tree.Checks.N16_20107.chunk_checked : Good rows303 tails303 20107 20235) (good_trans (FullSem.good_of_checks303 20235 128 Zimin.F42.Z3Tree.Checks.N16_20235.chunk_checked : Good rows303 tails303 20235 20363) (good_trans (FullSem.good_of_checks303 20363 128 Zimin.F42.Z3Tree.Checks.N16_20363.chunk_checked : Good rows303 tails303 20363 20491) (good_trans (FullSem.good_of_checks303 20491 128 Zimin.F42.Z3Tree.Checks.N16_20491.chunk_checked : Good rows303 tails303 20491 20619) (good_trans (FullSem.good_of_checks303 20619 128 Zimin.F42.Z3Tree.Checks.N16_20619.chunk_checked : Good rows303 tails303 20619 20747) (good_trans (FullSem.good_of_checks303 20747 128 Zimin.F42.Z3Tree.Checks.N16_20747.chunk_checked : Good rows303 tails303 20747 20875) (good_trans (FullSem.good_of_checks303 20875 128 Zimin.F42.Z3Tree.Checks.N16_20875.chunk_checked : Good rows303 tails303 20875 21003) (good_trans (FullSem.good_of_checks303 21003 128 Zimin.F42.Z3Tree.Checks.N16_21003.chunk_checked : Good rows303 tails303 21003 21131) (good_trans (FullSem.good_of_checks303 21131 128 Zimin.F42.Z3Tree.Checks.N16_21131.chunk_checked : Good rows303 tails303 21131 21259) (FullSem.good_of_checks303 21259 94 Zimin.F42.Z3Tree.Checks.N16_21259.chunk_checked : Good rows303 tails303 21259 21353)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN16_1
