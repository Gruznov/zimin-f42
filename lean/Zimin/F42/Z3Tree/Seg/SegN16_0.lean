import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Node16
import Zimin.F42.Z3Tree.Checks.N16_15243
import Zimin.F42.Z3Tree.Checks.N16_15371
import Zimin.F42.Z3Tree.Checks.N16_15499
import Zimin.F42.Z3Tree.Checks.N16_15627
import Zimin.F42.Z3Tree.Checks.N16_15755
import Zimin.F42.Z3Tree.Checks.N16_15883
import Zimin.F42.Z3Tree.Checks.N16_16011
import Zimin.F42.Z3Tree.Checks.N16_16139
import Zimin.F42.Z3Tree.Checks.N16_16267
import Zimin.F42.Z3Tree.Checks.N16_16395
import Zimin.F42.Z3Tree.Checks.N16_16523
import Zimin.F42.Z3Tree.Checks.N16_16651
import Zimin.F42.Z3Tree.Checks.N16_16779
import Zimin.F42.Z3Tree.Checks.N16_16907
import Zimin.F42.Z3Tree.Checks.N16_17035
import Zimin.F42.Z3Tree.Checks.N16_17163
import Zimin.F42.Z3Tree.Checks.N16_17291
import Zimin.F42.Z3Tree.Checks.N16_17419
import Zimin.F42.Z3Tree.Checks.N16_17547
import Zimin.F42.Z3Tree.Checks.N16_17675
import Zimin.F42.Z3Tree.Checks.N16_17803
import Zimin.F42.Z3Tree.Checks.N16_17931
import Zimin.F42.Z3Tree.Checks.N16_18059
import Zimin.F42.Z3Tree.Checks.N16_18187

/-!
# Full tree — segment `SegN16_0` (length 16): `node` on the IDs 15115 … 18314

The interval of 24 check modules and `Node16`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN16_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 15115 18315 :=
  good_trans (FullSem.good_of_checks303 15115 128 Zimin.F42.Z3Full.Checks.Node16.chunk_checked : Good rows303 tails303 15115 15243) (good_trans (FullSem.good_of_checks303 15243 128 Zimin.F42.Z3Tree.Checks.N16_15243.chunk_checked : Good rows303 tails303 15243 15371) (good_trans (FullSem.good_of_checks303 15371 128 Zimin.F42.Z3Tree.Checks.N16_15371.chunk_checked : Good rows303 tails303 15371 15499) (good_trans (FullSem.good_of_checks303 15499 128 Zimin.F42.Z3Tree.Checks.N16_15499.chunk_checked : Good rows303 tails303 15499 15627) (good_trans (FullSem.good_of_checks303 15627 128 Zimin.F42.Z3Tree.Checks.N16_15627.chunk_checked : Good rows303 tails303 15627 15755) (good_trans (FullSem.good_of_checks303 15755 128 Zimin.F42.Z3Tree.Checks.N16_15755.chunk_checked : Good rows303 tails303 15755 15883) (good_trans (FullSem.good_of_checks303 15883 128 Zimin.F42.Z3Tree.Checks.N16_15883.chunk_checked : Good rows303 tails303 15883 16011) (good_trans (FullSem.good_of_checks303 16011 128 Zimin.F42.Z3Tree.Checks.N16_16011.chunk_checked : Good rows303 tails303 16011 16139) (good_trans (FullSem.good_of_checks303 16139 128 Zimin.F42.Z3Tree.Checks.N16_16139.chunk_checked : Good rows303 tails303 16139 16267) (good_trans (FullSem.good_of_checks303 16267 128 Zimin.F42.Z3Tree.Checks.N16_16267.chunk_checked : Good rows303 tails303 16267 16395) (good_trans (FullSem.good_of_checks303 16395 128 Zimin.F42.Z3Tree.Checks.N16_16395.chunk_checked : Good rows303 tails303 16395 16523) (good_trans (FullSem.good_of_checks303 16523 128 Zimin.F42.Z3Tree.Checks.N16_16523.chunk_checked : Good rows303 tails303 16523 16651) (good_trans (FullSem.good_of_checks303 16651 128 Zimin.F42.Z3Tree.Checks.N16_16651.chunk_checked : Good rows303 tails303 16651 16779) (good_trans (FullSem.good_of_checks303 16779 128 Zimin.F42.Z3Tree.Checks.N16_16779.chunk_checked : Good rows303 tails303 16779 16907) (good_trans (FullSem.good_of_checks303 16907 128 Zimin.F42.Z3Tree.Checks.N16_16907.chunk_checked : Good rows303 tails303 16907 17035) (good_trans (FullSem.good_of_checks303 17035 128 Zimin.F42.Z3Tree.Checks.N16_17035.chunk_checked : Good rows303 tails303 17035 17163) (good_trans (FullSem.good_of_checks303 17163 128 Zimin.F42.Z3Tree.Checks.N16_17163.chunk_checked : Good rows303 tails303 17163 17291) (good_trans (FullSem.good_of_checks303 17291 128 Zimin.F42.Z3Tree.Checks.N16_17291.chunk_checked : Good rows303 tails303 17291 17419) (good_trans (FullSem.good_of_checks303 17419 128 Zimin.F42.Z3Tree.Checks.N16_17419.chunk_checked : Good rows303 tails303 17419 17547) (good_trans (FullSem.good_of_checks303 17547 128 Zimin.F42.Z3Tree.Checks.N16_17547.chunk_checked : Good rows303 tails303 17547 17675) (good_trans (FullSem.good_of_checks303 17675 128 Zimin.F42.Z3Tree.Checks.N16_17675.chunk_checked : Good rows303 tails303 17675 17803) (good_trans (FullSem.good_of_checks303 17803 128 Zimin.F42.Z3Tree.Checks.N16_17803.chunk_checked : Good rows303 tails303 17803 17931) (good_trans (FullSem.good_of_checks303 17931 128 Zimin.F42.Z3Tree.Checks.N16_17931.chunk_checked : Good rows303 tails303 17931 18059) (good_trans (FullSem.good_of_checks303 18059 128 Zimin.F42.Z3Tree.Checks.N16_18059.chunk_checked : Good rows303 tails303 18059 18187) (FullSem.good_of_checks303 18187 128 Zimin.F42.Z3Tree.Checks.N16_18187.chunk_checked : Good rows303 tails303 18187 18315))))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN16_0
