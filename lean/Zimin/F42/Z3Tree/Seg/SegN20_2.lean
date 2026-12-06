import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N20_52563
import Zimin.F42.Z3Tree.Checks.N20_52691
import Zimin.F42.Z3Tree.Checks.N20_52819
import Zimin.F42.Z3Tree.Checks.N20_52947
import Zimin.F42.Z3Tree.Checks.N20_53075
import Zimin.F42.Z3Tree.Checks.N20_53203
import Zimin.F42.Z3Tree.Checks.N20_53331
import Zimin.F42.Z3Tree.Checks.N20_53459
import Zimin.F42.Z3Tree.Checks.N20_53587
import Zimin.F42.Z3Tree.Checks.N20_53715
import Zimin.F42.Z3Tree.Checks.N20_53843
import Zimin.F42.Z3Tree.Checks.N20_53971
import Zimin.F42.Z3Tree.Checks.N20_54099
import Zimin.F42.Z3Tree.Checks.N20_54227
import Zimin.F42.Z3Tree.Checks.N20_54355
import Zimin.F42.Z3Tree.Checks.N20_54483
import Zimin.F42.Z3Tree.Checks.N20_54611
import Zimin.F42.Z3Tree.Checks.N20_54739

/-!
# Full tree — segment `SegN20_2` (length 20): `node` on the IDs 52563 … 54810

The interval of 18 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN20_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 52563 54811 :=
  good_trans (FullSem.good_of_checks303 52563 128 Zimin.F42.Z3Tree.Checks.N20_52563.chunk_checked : Good rows303 tails303 52563 52691) (good_trans (FullSem.good_of_checks303 52691 128 Zimin.F42.Z3Tree.Checks.N20_52691.chunk_checked : Good rows303 tails303 52691 52819) (good_trans (FullSem.good_of_checks303 52819 128 Zimin.F42.Z3Tree.Checks.N20_52819.chunk_checked : Good rows303 tails303 52819 52947) (good_trans (FullSem.good_of_checks303 52947 128 Zimin.F42.Z3Tree.Checks.N20_52947.chunk_checked : Good rows303 tails303 52947 53075) (good_trans (FullSem.good_of_checks303 53075 128 Zimin.F42.Z3Tree.Checks.N20_53075.chunk_checked : Good rows303 tails303 53075 53203) (good_trans (FullSem.good_of_checks303 53203 128 Zimin.F42.Z3Tree.Checks.N20_53203.chunk_checked : Good rows303 tails303 53203 53331) (good_trans (FullSem.good_of_checks303 53331 128 Zimin.F42.Z3Tree.Checks.N20_53331.chunk_checked : Good rows303 tails303 53331 53459) (good_trans (FullSem.good_of_checks303 53459 128 Zimin.F42.Z3Tree.Checks.N20_53459.chunk_checked : Good rows303 tails303 53459 53587) (good_trans (FullSem.good_of_checks303 53587 128 Zimin.F42.Z3Tree.Checks.N20_53587.chunk_checked : Good rows303 tails303 53587 53715) (good_trans (FullSem.good_of_checks303 53715 128 Zimin.F42.Z3Tree.Checks.N20_53715.chunk_checked : Good rows303 tails303 53715 53843) (good_trans (FullSem.good_of_checks303 53843 128 Zimin.F42.Z3Tree.Checks.N20_53843.chunk_checked : Good rows303 tails303 53843 53971) (good_trans (FullSem.good_of_checks303 53971 128 Zimin.F42.Z3Tree.Checks.N20_53971.chunk_checked : Good rows303 tails303 53971 54099) (good_trans (FullSem.good_of_checks303 54099 128 Zimin.F42.Z3Tree.Checks.N20_54099.chunk_checked : Good rows303 tails303 54099 54227) (good_trans (FullSem.good_of_checks303 54227 128 Zimin.F42.Z3Tree.Checks.N20_54227.chunk_checked : Good rows303 tails303 54227 54355) (good_trans (FullSem.good_of_checks303 54355 128 Zimin.F42.Z3Tree.Checks.N20_54355.chunk_checked : Good rows303 tails303 54355 54483) (good_trans (FullSem.good_of_checks303 54483 128 Zimin.F42.Z3Tree.Checks.N20_54483.chunk_checked : Good rows303 tails303 54483 54611) (good_trans (FullSem.good_of_checks303 54611 128 Zimin.F42.Z3Tree.Checks.N20_54611.chunk_checked : Good rows303 tails303 54611 54739) (FullSem.good_of_checks303 54739 72 Zimin.F42.Z3Tree.Checks.N20_54739.chunk_checked : Good rows303 tails303 54739 54811)))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN20_2
