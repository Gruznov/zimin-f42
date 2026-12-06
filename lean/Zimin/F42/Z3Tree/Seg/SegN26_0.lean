import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N26_76469
import Zimin.F42.Z3Tree.Checks.N26_76597
import Zimin.F42.Z3Tree.Checks.N26_76725
import Zimin.F42.Z3Tree.Checks.N26_76853
import Zimin.F42.Z3Tree.Checks.N26_76981

/-!
# Full tree — segment `SegN26_0` (length 26): `node` on the IDs 76469 … 77108

The interval of 5 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN26_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 76469 77109 :=
  good_trans (FullSem.good_of_checks303 76469 128 Zimin.F42.Z3Tree.Checks.N26_76469.chunk_checked : Good rows303 tails303 76469 76597) (good_trans (FullSem.good_of_checks303 76597 128 Zimin.F42.Z3Tree.Checks.N26_76597.chunk_checked : Good rows303 tails303 76597 76725) (good_trans (FullSem.good_of_checks303 76725 128 Zimin.F42.Z3Tree.Checks.N26_76725.chunk_checked : Good rows303 tails303 76725 76853) (good_trans (FullSem.good_of_checks303 76853 128 Zimin.F42.Z3Tree.Checks.N26_76853.chunk_checked : Good rows303 tails303 76853 76981) (FullSem.good_of_checks303 76981 128 Zimin.F42.Z3Tree.Checks.N26_76981.chunk_checked : Good rows303 tails303 76981 77109))))
end Zimin.F42.Z3Tree.Seg.SegN26_0
