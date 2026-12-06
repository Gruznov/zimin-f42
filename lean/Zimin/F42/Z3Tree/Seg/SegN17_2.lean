import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N17_27497
import Zimin.F42.Z3Tree.Checks.N17_27625
import Zimin.F42.Z3Tree.Checks.N17_27753
import Zimin.F42.Z3Tree.Checks.N17_27881
import Zimin.F42.Z3Tree.Checks.N17_28009
import Zimin.F42.Z3Tree.Checks.N17_28137
import Zimin.F42.Z3Tree.Checks.N17_28265
import Zimin.F42.Z3Tree.Checks.N17_28393
import Zimin.F42.Z3Tree.Checks.N17_28521
import Zimin.F42.Z3Tree.Checks.N17_28649
import Zimin.F42.Z3Tree.Checks.N17_28777

/-!
# Full tree — segment `SegN17_2` (length 17): `node` on the IDs 27497 … 28896

The interval of 11 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN17_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 27497 28897 :=
  good_trans (FullSem.good_of_checks303 27497 128 Zimin.F42.Z3Tree.Checks.N17_27497.chunk_checked : Good rows303 tails303 27497 27625) (good_trans (FullSem.good_of_checks303 27625 128 Zimin.F42.Z3Tree.Checks.N17_27625.chunk_checked : Good rows303 tails303 27625 27753) (good_trans (FullSem.good_of_checks303 27753 128 Zimin.F42.Z3Tree.Checks.N17_27753.chunk_checked : Good rows303 tails303 27753 27881) (good_trans (FullSem.good_of_checks303 27881 128 Zimin.F42.Z3Tree.Checks.N17_27881.chunk_checked : Good rows303 tails303 27881 28009) (good_trans (FullSem.good_of_checks303 28009 128 Zimin.F42.Z3Tree.Checks.N17_28009.chunk_checked : Good rows303 tails303 28009 28137) (good_trans (FullSem.good_of_checks303 28137 128 Zimin.F42.Z3Tree.Checks.N17_28137.chunk_checked : Good rows303 tails303 28137 28265) (good_trans (FullSem.good_of_checks303 28265 128 Zimin.F42.Z3Tree.Checks.N17_28265.chunk_checked : Good rows303 tails303 28265 28393) (good_trans (FullSem.good_of_checks303 28393 128 Zimin.F42.Z3Tree.Checks.N17_28393.chunk_checked : Good rows303 tails303 28393 28521) (good_trans (FullSem.good_of_checks303 28521 128 Zimin.F42.Z3Tree.Checks.N17_28521.chunk_checked : Good rows303 tails303 28521 28649) (good_trans (FullSem.good_of_checks303 28649 128 Zimin.F42.Z3Tree.Checks.N17_28649.chunk_checked : Good rows303 tails303 28649 28777) (FullSem.good_of_checks303 28777 120 Zimin.F42.Z3Tree.Checks.N17_28777.chunk_checked : Good rows303 tails303 28777 28897))))))))))
end Zimin.F42.Z3Tree.Seg.SegN17_2
