import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N21_57883
import Zimin.F42.Z3Tree.Checks.N21_58011
import Zimin.F42.Z3Tree.Checks.N21_58139
import Zimin.F42.Z3Tree.Checks.N21_58267
import Zimin.F42.Z3Tree.Checks.N21_58395
import Zimin.F42.Z3Tree.Checks.N21_58523
import Zimin.F42.Z3Tree.Checks.N21_58651
import Zimin.F42.Z3Tree.Checks.N21_58779
import Zimin.F42.Z3Tree.Checks.N21_58907
import Zimin.F42.Z3Tree.Checks.N21_59035
import Zimin.F42.Z3Tree.Checks.N21_59163
import Zimin.F42.Z3Tree.Checks.N21_59291
import Zimin.F42.Z3Tree.Checks.N21_59419
import Zimin.F42.Z3Tree.Checks.N21_59547
import Zimin.F42.Z3Tree.Checks.N21_59675
import Zimin.F42.Z3Tree.Checks.N21_59803
import Zimin.F42.Z3Tree.Checks.N21_59931
import Zimin.F42.Z3Tree.Checks.N21_60059
import Zimin.F42.Z3Tree.Checks.N21_60187
import Zimin.F42.Z3Tree.Checks.N21_60315
import Zimin.F42.Z3Tree.Checks.N21_60443
import Zimin.F42.Z3Tree.Checks.N21_60571
import Zimin.F42.Z3Tree.Checks.N21_60699
import Zimin.F42.Z3Tree.Checks.N21_60827

/-!
# Full tree — segment `SegN21_1` (length 21): `node` on the IDs 57883 … 60954

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN21_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 57883 60955 :=
  good_trans (FullSem.good_of_checks303 57883 128 Zimin.F42.Z3Tree.Checks.N21_57883.chunk_checked : Good rows303 tails303 57883 58011) (good_trans (FullSem.good_of_checks303 58011 128 Zimin.F42.Z3Tree.Checks.N21_58011.chunk_checked : Good rows303 tails303 58011 58139) (good_trans (FullSem.good_of_checks303 58139 128 Zimin.F42.Z3Tree.Checks.N21_58139.chunk_checked : Good rows303 tails303 58139 58267) (good_trans (FullSem.good_of_checks303 58267 128 Zimin.F42.Z3Tree.Checks.N21_58267.chunk_checked : Good rows303 tails303 58267 58395) (good_trans (FullSem.good_of_checks303 58395 128 Zimin.F42.Z3Tree.Checks.N21_58395.chunk_checked : Good rows303 tails303 58395 58523) (good_trans (FullSem.good_of_checks303 58523 128 Zimin.F42.Z3Tree.Checks.N21_58523.chunk_checked : Good rows303 tails303 58523 58651) (good_trans (FullSem.good_of_checks303 58651 128 Zimin.F42.Z3Tree.Checks.N21_58651.chunk_checked : Good rows303 tails303 58651 58779) (good_trans (FullSem.good_of_checks303 58779 128 Zimin.F42.Z3Tree.Checks.N21_58779.chunk_checked : Good rows303 tails303 58779 58907) (good_trans (FullSem.good_of_checks303 58907 128 Zimin.F42.Z3Tree.Checks.N21_58907.chunk_checked : Good rows303 tails303 58907 59035) (good_trans (FullSem.good_of_checks303 59035 128 Zimin.F42.Z3Tree.Checks.N21_59035.chunk_checked : Good rows303 tails303 59035 59163) (good_trans (FullSem.good_of_checks303 59163 128 Zimin.F42.Z3Tree.Checks.N21_59163.chunk_checked : Good rows303 tails303 59163 59291) (good_trans (FullSem.good_of_checks303 59291 128 Zimin.F42.Z3Tree.Checks.N21_59291.chunk_checked : Good rows303 tails303 59291 59419) (good_trans (FullSem.good_of_checks303 59419 128 Zimin.F42.Z3Tree.Checks.N21_59419.chunk_checked : Good rows303 tails303 59419 59547) (good_trans (FullSem.good_of_checks303 59547 128 Zimin.F42.Z3Tree.Checks.N21_59547.chunk_checked : Good rows303 tails303 59547 59675) (good_trans (FullSem.good_of_checks303 59675 128 Zimin.F42.Z3Tree.Checks.N21_59675.chunk_checked : Good rows303 tails303 59675 59803) (good_trans (FullSem.good_of_checks303 59803 128 Zimin.F42.Z3Tree.Checks.N21_59803.chunk_checked : Good rows303 tails303 59803 59931) (good_trans (FullSem.good_of_checks303 59931 128 Zimin.F42.Z3Tree.Checks.N21_59931.chunk_checked : Good rows303 tails303 59931 60059) (good_trans (FullSem.good_of_checks303 60059 128 Zimin.F42.Z3Tree.Checks.N21_60059.chunk_checked : Good rows303 tails303 60059 60187) (good_trans (FullSem.good_of_checks303 60187 128 Zimin.F42.Z3Tree.Checks.N21_60187.chunk_checked : Good rows303 tails303 60187 60315) (good_trans (FullSem.good_of_checks303 60315 128 Zimin.F42.Z3Tree.Checks.N21_60315.chunk_checked : Good rows303 tails303 60315 60443) (good_trans (FullSem.good_of_checks303 60443 128 Zimin.F42.Z3Tree.Checks.N21_60443.chunk_checked : Good rows303 tails303 60443 60571) (good_trans (FullSem.good_of_checks303 60571 128 Zimin.F42.Z3Tree.Checks.N21_60571.chunk_checked : Good rows303 tails303 60571 60699) (good_trans (FullSem.good_of_checks303 60699 128 Zimin.F42.Z3Tree.Checks.N21_60699.chunk_checked : Good rows303 tails303 60699 60827) (FullSem.good_of_checks303 60827 128 Zimin.F42.Z3Tree.Checks.N21_60827.chunk_checked : Good rows303 tails303 60827 60955)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN21_1
