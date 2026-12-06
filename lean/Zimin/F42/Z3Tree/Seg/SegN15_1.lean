import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N15_13335
import Zimin.F42.Z3Tree.Checks.N15_13463
import Zimin.F42.Z3Tree.Checks.N15_13591
import Zimin.F42.Z3Tree.Checks.N15_13719
import Zimin.F42.Z3Tree.Checks.N15_13847
import Zimin.F42.Z3Tree.Checks.N15_13975
import Zimin.F42.Z3Tree.Checks.N15_14103
import Zimin.F42.Z3Tree.Checks.N15_14231
import Zimin.F42.Z3Tree.Checks.N15_14359
import Zimin.F42.Z3Tree.Checks.N15_14487
import Zimin.F42.Z3Tree.Checks.N15_14615
import Zimin.F42.Z3Tree.Checks.N15_14743
import Zimin.F42.Z3Tree.Checks.N15_14871
import Zimin.F42.Z3Tree.Checks.N15_14999

/-!
# Full tree — segment `SegN15_1` (length 15): `node` on the IDs 13335 … 15114

The interval of 14 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN15_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 13335 15115 :=
  good_trans (FullSem.good_of_checks303 13335 128 Zimin.F42.Z3Tree.Checks.N15_13335.chunk_checked : Good rows303 tails303 13335 13463) (good_trans (FullSem.good_of_checks303 13463 128 Zimin.F42.Z3Tree.Checks.N15_13463.chunk_checked : Good rows303 tails303 13463 13591) (good_trans (FullSem.good_of_checks303 13591 128 Zimin.F42.Z3Tree.Checks.N15_13591.chunk_checked : Good rows303 tails303 13591 13719) (good_trans (FullSem.good_of_checks303 13719 128 Zimin.F42.Z3Tree.Checks.N15_13719.chunk_checked : Good rows303 tails303 13719 13847) (good_trans (FullSem.good_of_checks303 13847 128 Zimin.F42.Z3Tree.Checks.N15_13847.chunk_checked : Good rows303 tails303 13847 13975) (good_trans (FullSem.good_of_checks303 13975 128 Zimin.F42.Z3Tree.Checks.N15_13975.chunk_checked : Good rows303 tails303 13975 14103) (good_trans (FullSem.good_of_checks303 14103 128 Zimin.F42.Z3Tree.Checks.N15_14103.chunk_checked : Good rows303 tails303 14103 14231) (good_trans (FullSem.good_of_checks303 14231 128 Zimin.F42.Z3Tree.Checks.N15_14231.chunk_checked : Good rows303 tails303 14231 14359) (good_trans (FullSem.good_of_checks303 14359 128 Zimin.F42.Z3Tree.Checks.N15_14359.chunk_checked : Good rows303 tails303 14359 14487) (good_trans (FullSem.good_of_checks303 14487 128 Zimin.F42.Z3Tree.Checks.N15_14487.chunk_checked : Good rows303 tails303 14487 14615) (good_trans (FullSem.good_of_checks303 14615 128 Zimin.F42.Z3Tree.Checks.N15_14615.chunk_checked : Good rows303 tails303 14615 14743) (good_trans (FullSem.good_of_checks303 14743 128 Zimin.F42.Z3Tree.Checks.N15_14743.chunk_checked : Good rows303 tails303 14743 14871) (good_trans (FullSem.good_of_checks303 14871 128 Zimin.F42.Z3Tree.Checks.N15_14871.chunk_checked : Good rows303 tails303 14871 14999) (FullSem.good_of_checks303 14999 116 Zimin.F42.Z3Tree.Checks.N15_14999.chunk_checked : Good rows303 tails303 14999 15115)))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN15_1
