import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N19_37411
import Zimin.F42.Z3Tree.Checks.N19_37539
import Zimin.F42.Z3Tree.Checks.N19_37667
import Zimin.F42.Z3Tree.Checks.N19_37795
import Zimin.F42.Z3Tree.Checks.N19_37923
import Zimin.F42.Z3Tree.Checks.N19_38051
import Zimin.F42.Z3Tree.Checks.N19_38179
import Zimin.F42.Z3Tree.Checks.N19_38307
import Zimin.F42.Z3Tree.Checks.N19_38435
import Zimin.F42.Z3Tree.Checks.N19_38563
import Zimin.F42.Z3Tree.Checks.N19_38691
import Zimin.F42.Z3Tree.Checks.N19_38819
import Zimin.F42.Z3Tree.Checks.N19_38947
import Zimin.F42.Z3Tree.Checks.N19_39075
import Zimin.F42.Z3Tree.Checks.N19_39203
import Zimin.F42.Z3Tree.Checks.N19_39331
import Zimin.F42.Z3Tree.Checks.N19_39459
import Zimin.F42.Z3Tree.Checks.N19_39587
import Zimin.F42.Z3Tree.Checks.N19_39715
import Zimin.F42.Z3Tree.Checks.N19_39843
import Zimin.F42.Z3Tree.Checks.N19_39971
import Zimin.F42.Z3Tree.Checks.N19_40099
import Zimin.F42.Z3Tree.Checks.N19_40227
import Zimin.F42.Z3Tree.Checks.N19_40355

/-!
# Full tree — segment `SegN19_0` (length 19): `node` on the IDs 37411 … 40482

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN19_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 37411 40483 :=
  good_trans (FullSem.good_of_checks303 37411 128 Zimin.F42.Z3Tree.Checks.N19_37411.chunk_checked : Good rows303 tails303 37411 37539) (good_trans (FullSem.good_of_checks303 37539 128 Zimin.F42.Z3Tree.Checks.N19_37539.chunk_checked : Good rows303 tails303 37539 37667) (good_trans (FullSem.good_of_checks303 37667 128 Zimin.F42.Z3Tree.Checks.N19_37667.chunk_checked : Good rows303 tails303 37667 37795) (good_trans (FullSem.good_of_checks303 37795 128 Zimin.F42.Z3Tree.Checks.N19_37795.chunk_checked : Good rows303 tails303 37795 37923) (good_trans (FullSem.good_of_checks303 37923 128 Zimin.F42.Z3Tree.Checks.N19_37923.chunk_checked : Good rows303 tails303 37923 38051) (good_trans (FullSem.good_of_checks303 38051 128 Zimin.F42.Z3Tree.Checks.N19_38051.chunk_checked : Good rows303 tails303 38051 38179) (good_trans (FullSem.good_of_checks303 38179 128 Zimin.F42.Z3Tree.Checks.N19_38179.chunk_checked : Good rows303 tails303 38179 38307) (good_trans (FullSem.good_of_checks303 38307 128 Zimin.F42.Z3Tree.Checks.N19_38307.chunk_checked : Good rows303 tails303 38307 38435) (good_trans (FullSem.good_of_checks303 38435 128 Zimin.F42.Z3Tree.Checks.N19_38435.chunk_checked : Good rows303 tails303 38435 38563) (good_trans (FullSem.good_of_checks303 38563 128 Zimin.F42.Z3Tree.Checks.N19_38563.chunk_checked : Good rows303 tails303 38563 38691) (good_trans (FullSem.good_of_checks303 38691 128 Zimin.F42.Z3Tree.Checks.N19_38691.chunk_checked : Good rows303 tails303 38691 38819) (good_trans (FullSem.good_of_checks303 38819 128 Zimin.F42.Z3Tree.Checks.N19_38819.chunk_checked : Good rows303 tails303 38819 38947) (good_trans (FullSem.good_of_checks303 38947 128 Zimin.F42.Z3Tree.Checks.N19_38947.chunk_checked : Good rows303 tails303 38947 39075) (good_trans (FullSem.good_of_checks303 39075 128 Zimin.F42.Z3Tree.Checks.N19_39075.chunk_checked : Good rows303 tails303 39075 39203) (good_trans (FullSem.good_of_checks303 39203 128 Zimin.F42.Z3Tree.Checks.N19_39203.chunk_checked : Good rows303 tails303 39203 39331) (good_trans (FullSem.good_of_checks303 39331 128 Zimin.F42.Z3Tree.Checks.N19_39331.chunk_checked : Good rows303 tails303 39331 39459) (good_trans (FullSem.good_of_checks303 39459 128 Zimin.F42.Z3Tree.Checks.N19_39459.chunk_checked : Good rows303 tails303 39459 39587) (good_trans (FullSem.good_of_checks303 39587 128 Zimin.F42.Z3Tree.Checks.N19_39587.chunk_checked : Good rows303 tails303 39587 39715) (good_trans (FullSem.good_of_checks303 39715 128 Zimin.F42.Z3Tree.Checks.N19_39715.chunk_checked : Good rows303 tails303 39715 39843) (good_trans (FullSem.good_of_checks303 39843 128 Zimin.F42.Z3Tree.Checks.N19_39843.chunk_checked : Good rows303 tails303 39843 39971) (good_trans (FullSem.good_of_checks303 39971 128 Zimin.F42.Z3Tree.Checks.N19_39971.chunk_checked : Good rows303 tails303 39971 40099) (good_trans (FullSem.good_of_checks303 40099 128 Zimin.F42.Z3Tree.Checks.N19_40099.chunk_checked : Good rows303 tails303 40099 40227) (good_trans (FullSem.good_of_checks303 40227 128 Zimin.F42.Z3Tree.Checks.N19_40227.chunk_checked : Good rows303 tails303 40227 40355) (FullSem.good_of_checks303 40355 128 Zimin.F42.Z3Tree.Checks.N19_40355.chunk_checked : Good rows303 tails303 40355 40483)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN19_0
