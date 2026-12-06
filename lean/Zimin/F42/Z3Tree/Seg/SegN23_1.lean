import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N23_71259
import Zimin.F42.Z3Tree.Checks.N23_71387
import Zimin.F42.Z3Tree.Checks.N23_71515
import Zimin.F42.Z3Tree.Checks.N23_71643
import Zimin.F42.Z3Tree.Checks.N23_71771
import Zimin.F42.Z3Tree.Checks.N23_71899
import Zimin.F42.Z3Tree.Checks.N23_72027
import Zimin.F42.Z3Tree.Checks.N23_72155
import Zimin.F42.Z3Tree.Checks.N23_72283

/-!
# Full tree — segment `SegN23_1` (length 23): `node` on the IDs 71259 … 72390

The interval of 9 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN23_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 71259 72391 :=
  good_trans (FullSem.good_of_checks303 71259 128 Zimin.F42.Z3Tree.Checks.N23_71259.chunk_checked : Good rows303 tails303 71259 71387) (good_trans (FullSem.good_of_checks303 71387 128 Zimin.F42.Z3Tree.Checks.N23_71387.chunk_checked : Good rows303 tails303 71387 71515) (good_trans (FullSem.good_of_checks303 71515 128 Zimin.F42.Z3Tree.Checks.N23_71515.chunk_checked : Good rows303 tails303 71515 71643) (good_trans (FullSem.good_of_checks303 71643 128 Zimin.F42.Z3Tree.Checks.N23_71643.chunk_checked : Good rows303 tails303 71643 71771) (good_trans (FullSem.good_of_checks303 71771 128 Zimin.F42.Z3Tree.Checks.N23_71771.chunk_checked : Good rows303 tails303 71771 71899) (good_trans (FullSem.good_of_checks303 71899 128 Zimin.F42.Z3Tree.Checks.N23_71899.chunk_checked : Good rows303 tails303 71899 72027) (good_trans (FullSem.good_of_checks303 72027 128 Zimin.F42.Z3Tree.Checks.N23_72027.chunk_checked : Good rows303 tails303 72027 72155) (good_trans (FullSem.good_of_checks303 72155 128 Zimin.F42.Z3Tree.Checks.N23_72155.chunk_checked : Good rows303 tails303 72155 72283) (FullSem.good_of_checks303 72283 108 Zimin.F42.Z3Tree.Checks.N23_72283.chunk_checked : Good rows303 tails303 72283 72391))))))))
end Zimin.F42.Z3Tree.Seg.SegN23_1
