import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N22_65347
import Zimin.F42.Z3Tree.Checks.N22_65475
import Zimin.F42.Z3Tree.Checks.N22_65603
import Zimin.F42.Z3Tree.Checks.N22_65731
import Zimin.F42.Z3Tree.Checks.N22_65859
import Zimin.F42.Z3Tree.Checks.N22_65987
import Zimin.F42.Z3Tree.Checks.N22_66115
import Zimin.F42.Z3Tree.Checks.N22_66243
import Zimin.F42.Z3Tree.Checks.N22_66371
import Zimin.F42.Z3Tree.Checks.N22_66499
import Zimin.F42.Z3Tree.Checks.N22_66627
import Zimin.F42.Z3Tree.Checks.N22_66755
import Zimin.F42.Z3Tree.Checks.N22_66883
import Zimin.F42.Z3Tree.Checks.N22_67011
import Zimin.F42.Z3Tree.Checks.N22_67139
import Zimin.F42.Z3Tree.Checks.N22_67267
import Zimin.F42.Z3Tree.Checks.N22_67395
import Zimin.F42.Z3Tree.Checks.N22_67523
import Zimin.F42.Z3Tree.Checks.N22_67651
import Zimin.F42.Z3Tree.Checks.N22_67779
import Zimin.F42.Z3Tree.Checks.N22_67907
import Zimin.F42.Z3Tree.Checks.N22_68035
import Zimin.F42.Z3Tree.Checks.N22_68163

/-!
# Full tree — segment `SegN22_1` (length 22): `node` on the IDs 65347 … 68186

The interval of 23 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN22_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 65347 68187 :=
  good_trans (FullSem.good_of_checks303 65347 128 Zimin.F42.Z3Tree.Checks.N22_65347.chunk_checked : Good rows303 tails303 65347 65475) (good_trans (FullSem.good_of_checks303 65475 128 Zimin.F42.Z3Tree.Checks.N22_65475.chunk_checked : Good rows303 tails303 65475 65603) (good_trans (FullSem.good_of_checks303 65603 128 Zimin.F42.Z3Tree.Checks.N22_65603.chunk_checked : Good rows303 tails303 65603 65731) (good_trans (FullSem.good_of_checks303 65731 128 Zimin.F42.Z3Tree.Checks.N22_65731.chunk_checked : Good rows303 tails303 65731 65859) (good_trans (FullSem.good_of_checks303 65859 128 Zimin.F42.Z3Tree.Checks.N22_65859.chunk_checked : Good rows303 tails303 65859 65987) (good_trans (FullSem.good_of_checks303 65987 128 Zimin.F42.Z3Tree.Checks.N22_65987.chunk_checked : Good rows303 tails303 65987 66115) (good_trans (FullSem.good_of_checks303 66115 128 Zimin.F42.Z3Tree.Checks.N22_66115.chunk_checked : Good rows303 tails303 66115 66243) (good_trans (FullSem.good_of_checks303 66243 128 Zimin.F42.Z3Tree.Checks.N22_66243.chunk_checked : Good rows303 tails303 66243 66371) (good_trans (FullSem.good_of_checks303 66371 128 Zimin.F42.Z3Tree.Checks.N22_66371.chunk_checked : Good rows303 tails303 66371 66499) (good_trans (FullSem.good_of_checks303 66499 128 Zimin.F42.Z3Tree.Checks.N22_66499.chunk_checked : Good rows303 tails303 66499 66627) (good_trans (FullSem.good_of_checks303 66627 128 Zimin.F42.Z3Tree.Checks.N22_66627.chunk_checked : Good rows303 tails303 66627 66755) (good_trans (FullSem.good_of_checks303 66755 128 Zimin.F42.Z3Tree.Checks.N22_66755.chunk_checked : Good rows303 tails303 66755 66883) (good_trans (FullSem.good_of_checks303 66883 128 Zimin.F42.Z3Tree.Checks.N22_66883.chunk_checked : Good rows303 tails303 66883 67011) (good_trans (FullSem.good_of_checks303 67011 128 Zimin.F42.Z3Tree.Checks.N22_67011.chunk_checked : Good rows303 tails303 67011 67139) (good_trans (FullSem.good_of_checks303 67139 128 Zimin.F42.Z3Tree.Checks.N22_67139.chunk_checked : Good rows303 tails303 67139 67267) (good_trans (FullSem.good_of_checks303 67267 128 Zimin.F42.Z3Tree.Checks.N22_67267.chunk_checked : Good rows303 tails303 67267 67395) (good_trans (FullSem.good_of_checks303 67395 128 Zimin.F42.Z3Tree.Checks.N22_67395.chunk_checked : Good rows303 tails303 67395 67523) (good_trans (FullSem.good_of_checks303 67523 128 Zimin.F42.Z3Tree.Checks.N22_67523.chunk_checked : Good rows303 tails303 67523 67651) (good_trans (FullSem.good_of_checks303 67651 128 Zimin.F42.Z3Tree.Checks.N22_67651.chunk_checked : Good rows303 tails303 67651 67779) (good_trans (FullSem.good_of_checks303 67779 128 Zimin.F42.Z3Tree.Checks.N22_67779.chunk_checked : Good rows303 tails303 67779 67907) (good_trans (FullSem.good_of_checks303 67907 128 Zimin.F42.Z3Tree.Checks.N22_67907.chunk_checked : Good rows303 tails303 67907 68035) (good_trans (FullSem.good_of_checks303 68035 128 Zimin.F42.Z3Tree.Checks.N22_68035.chunk_checked : Good rows303 tails303 68035 68163) (FullSem.good_of_checks303 68163 24 Zimin.F42.Z3Tree.Checks.N22_68163.chunk_checked : Good rows303 tails303 68163 68187))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN22_1
