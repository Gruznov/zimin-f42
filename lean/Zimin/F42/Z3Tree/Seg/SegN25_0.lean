import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N25_75037
import Zimin.F42.Z3Tree.Checks.N25_75165
import Zimin.F42.Z3Tree.Checks.N25_75293
import Zimin.F42.Z3Tree.Checks.N25_75421
import Zimin.F42.Z3Tree.Checks.N25_75549
import Zimin.F42.Z3Tree.Checks.N25_75677
import Zimin.F42.Z3Tree.Checks.N25_75805
import Zimin.F42.Z3Tree.Checks.N25_75933
import Zimin.F42.Z3Tree.Checks.N25_76061
import Zimin.F42.Z3Tree.Checks.N25_76189
import Zimin.F42.Z3Tree.Checks.N25_76317
import Zimin.F42.Z3Tree.Checks.N25_76445

/-!
# Full tree — segment `SegN25_0` (length 25): `node` on the IDs 75037 … 76468

The interval of 12 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN25_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 75037 76469 :=
  good_trans (FullSem.good_of_checks303 75037 128 Zimin.F42.Z3Tree.Checks.N25_75037.chunk_checked : Good rows303 tails303 75037 75165) (good_trans (FullSem.good_of_checks303 75165 128 Zimin.F42.Z3Tree.Checks.N25_75165.chunk_checked : Good rows303 tails303 75165 75293) (good_trans (FullSem.good_of_checks303 75293 128 Zimin.F42.Z3Tree.Checks.N25_75293.chunk_checked : Good rows303 tails303 75293 75421) (good_trans (FullSem.good_of_checks303 75421 128 Zimin.F42.Z3Tree.Checks.N25_75421.chunk_checked : Good rows303 tails303 75421 75549) (good_trans (FullSem.good_of_checks303 75549 128 Zimin.F42.Z3Tree.Checks.N25_75549.chunk_checked : Good rows303 tails303 75549 75677) (good_trans (FullSem.good_of_checks303 75677 128 Zimin.F42.Z3Tree.Checks.N25_75677.chunk_checked : Good rows303 tails303 75677 75805) (good_trans (FullSem.good_of_checks303 75805 128 Zimin.F42.Z3Tree.Checks.N25_75805.chunk_checked : Good rows303 tails303 75805 75933) (good_trans (FullSem.good_of_checks303 75933 128 Zimin.F42.Z3Tree.Checks.N25_75933.chunk_checked : Good rows303 tails303 75933 76061) (good_trans (FullSem.good_of_checks303 76061 128 Zimin.F42.Z3Tree.Checks.N25_76061.chunk_checked : Good rows303 tails303 76061 76189) (good_trans (FullSem.good_of_checks303 76189 128 Zimin.F42.Z3Tree.Checks.N25_76189.chunk_checked : Good rows303 tails303 76189 76317) (good_trans (FullSem.good_of_checks303 76317 128 Zimin.F42.Z3Tree.Checks.N25_76317.chunk_checked : Good rows303 tails303 76317 76445) (FullSem.good_of_checks303 76445 24 Zimin.F42.Z3Tree.Checks.N25_76445.chunk_checked : Good rows303 tails303 76445 76469)))))))))))
end Zimin.F42.Z3Tree.Seg.SegN25_0
