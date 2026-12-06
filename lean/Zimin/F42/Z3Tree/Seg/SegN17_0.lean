import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N17_21353
import Zimin.F42.Z3Tree.Checks.N17_21481
import Zimin.F42.Z3Tree.Checks.N17_21609
import Zimin.F42.Z3Tree.Checks.N17_21737
import Zimin.F42.Z3Tree.Checks.N17_21865
import Zimin.F42.Z3Tree.Checks.N17_21993
import Zimin.F42.Z3Tree.Checks.N17_22121
import Zimin.F42.Z3Tree.Checks.N17_22249
import Zimin.F42.Z3Tree.Checks.N17_22377
import Zimin.F42.Z3Tree.Checks.N17_22505
import Zimin.F42.Z3Tree.Checks.N17_22633
import Zimin.F42.Z3Tree.Checks.N17_22761
import Zimin.F42.Z3Tree.Checks.N17_22889
import Zimin.F42.Z3Tree.Checks.N17_23017
import Zimin.F42.Z3Tree.Checks.N17_23145
import Zimin.F42.Z3Tree.Checks.N17_23273
import Zimin.F42.Z3Tree.Checks.N17_23401
import Zimin.F42.Z3Tree.Checks.N17_23529
import Zimin.F42.Z3Tree.Checks.N17_23657
import Zimin.F42.Z3Tree.Checks.N17_23785
import Zimin.F42.Z3Tree.Checks.N17_23913
import Zimin.F42.Z3Tree.Checks.N17_24041
import Zimin.F42.Z3Tree.Checks.N17_24169
import Zimin.F42.Z3Tree.Checks.N17_24297

/-!
# Full tree — segment `SegN17_0` (length 17): `node` on the IDs 21353 … 24424

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN17_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 21353 24425 :=
  good_trans (FullSem.good_of_checks303 21353 128 Zimin.F42.Z3Tree.Checks.N17_21353.chunk_checked : Good rows303 tails303 21353 21481) (good_trans (FullSem.good_of_checks303 21481 128 Zimin.F42.Z3Tree.Checks.N17_21481.chunk_checked : Good rows303 tails303 21481 21609) (good_trans (FullSem.good_of_checks303 21609 128 Zimin.F42.Z3Tree.Checks.N17_21609.chunk_checked : Good rows303 tails303 21609 21737) (good_trans (FullSem.good_of_checks303 21737 128 Zimin.F42.Z3Tree.Checks.N17_21737.chunk_checked : Good rows303 tails303 21737 21865) (good_trans (FullSem.good_of_checks303 21865 128 Zimin.F42.Z3Tree.Checks.N17_21865.chunk_checked : Good rows303 tails303 21865 21993) (good_trans (FullSem.good_of_checks303 21993 128 Zimin.F42.Z3Tree.Checks.N17_21993.chunk_checked : Good rows303 tails303 21993 22121) (good_trans (FullSem.good_of_checks303 22121 128 Zimin.F42.Z3Tree.Checks.N17_22121.chunk_checked : Good rows303 tails303 22121 22249) (good_trans (FullSem.good_of_checks303 22249 128 Zimin.F42.Z3Tree.Checks.N17_22249.chunk_checked : Good rows303 tails303 22249 22377) (good_trans (FullSem.good_of_checks303 22377 128 Zimin.F42.Z3Tree.Checks.N17_22377.chunk_checked : Good rows303 tails303 22377 22505) (good_trans (FullSem.good_of_checks303 22505 128 Zimin.F42.Z3Tree.Checks.N17_22505.chunk_checked : Good rows303 tails303 22505 22633) (good_trans (FullSem.good_of_checks303 22633 128 Zimin.F42.Z3Tree.Checks.N17_22633.chunk_checked : Good rows303 tails303 22633 22761) (good_trans (FullSem.good_of_checks303 22761 128 Zimin.F42.Z3Tree.Checks.N17_22761.chunk_checked : Good rows303 tails303 22761 22889) (good_trans (FullSem.good_of_checks303 22889 128 Zimin.F42.Z3Tree.Checks.N17_22889.chunk_checked : Good rows303 tails303 22889 23017) (good_trans (FullSem.good_of_checks303 23017 128 Zimin.F42.Z3Tree.Checks.N17_23017.chunk_checked : Good rows303 tails303 23017 23145) (good_trans (FullSem.good_of_checks303 23145 128 Zimin.F42.Z3Tree.Checks.N17_23145.chunk_checked : Good rows303 tails303 23145 23273) (good_trans (FullSem.good_of_checks303 23273 128 Zimin.F42.Z3Tree.Checks.N17_23273.chunk_checked : Good rows303 tails303 23273 23401) (good_trans (FullSem.good_of_checks303 23401 128 Zimin.F42.Z3Tree.Checks.N17_23401.chunk_checked : Good rows303 tails303 23401 23529) (good_trans (FullSem.good_of_checks303 23529 128 Zimin.F42.Z3Tree.Checks.N17_23529.chunk_checked : Good rows303 tails303 23529 23657) (good_trans (FullSem.good_of_checks303 23657 128 Zimin.F42.Z3Tree.Checks.N17_23657.chunk_checked : Good rows303 tails303 23657 23785) (good_trans (FullSem.good_of_checks303 23785 128 Zimin.F42.Z3Tree.Checks.N17_23785.chunk_checked : Good rows303 tails303 23785 23913) (good_trans (FullSem.good_of_checks303 23913 128 Zimin.F42.Z3Tree.Checks.N17_23913.chunk_checked : Good rows303 tails303 23913 24041) (good_trans (FullSem.good_of_checks303 24041 128 Zimin.F42.Z3Tree.Checks.N17_24041.chunk_checked : Good rows303 tails303 24041 24169) (good_trans (FullSem.good_of_checks303 24169 128 Zimin.F42.Z3Tree.Checks.N17_24169.chunk_checked : Good rows303 tails303 24169 24297) (FullSem.good_of_checks303 24297 128 Zimin.F42.Z3Tree.Checks.N17_24297.chunk_checked : Good rows303 tails303 24297 24425)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN17_0
