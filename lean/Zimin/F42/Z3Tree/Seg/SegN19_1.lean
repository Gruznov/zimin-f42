import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N19_40483
import Zimin.F42.Z3Tree.Checks.N19_40611
import Zimin.F42.Z3Tree.Checks.N19_40739
import Zimin.F42.Z3Tree.Checks.N19_40867
import Zimin.F42.Z3Tree.Checks.N19_40995
import Zimin.F42.Z3Tree.Checks.N19_41123
import Zimin.F42.Z3Tree.Checks.N19_41251
import Zimin.F42.Z3Tree.Checks.N19_41379
import Zimin.F42.Z3Tree.Checks.N19_41507
import Zimin.F42.Z3Tree.Checks.N19_41635
import Zimin.F42.Z3Tree.Checks.N19_41763
import Zimin.F42.Z3Tree.Checks.N19_41891
import Zimin.F42.Z3Tree.Checks.N19_42019
import Zimin.F42.Z3Tree.Checks.N19_42147
import Zimin.F42.Z3Tree.Checks.N19_42275
import Zimin.F42.Z3Tree.Checks.N19_42403
import Zimin.F42.Z3Tree.Checks.N19_42531
import Zimin.F42.Z3Tree.Checks.N19_42659
import Zimin.F42.Z3Tree.Checks.N19_42787
import Zimin.F42.Z3Tree.Checks.N19_42915
import Zimin.F42.Z3Tree.Checks.N19_43043
import Zimin.F42.Z3Tree.Checks.N19_43171
import Zimin.F42.Z3Tree.Checks.N19_43299
import Zimin.F42.Z3Tree.Checks.N19_43427

/-!
# Full tree — segment `SegN19_1` (length 19): `node` on the IDs 40483 … 43554

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN19_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 40483 43555 :=
  good_trans (FullSem.good_of_checks303 40483 128 Zimin.F42.Z3Tree.Checks.N19_40483.chunk_checked : Good rows303 tails303 40483 40611) (good_trans (FullSem.good_of_checks303 40611 128 Zimin.F42.Z3Tree.Checks.N19_40611.chunk_checked : Good rows303 tails303 40611 40739) (good_trans (FullSem.good_of_checks303 40739 128 Zimin.F42.Z3Tree.Checks.N19_40739.chunk_checked : Good rows303 tails303 40739 40867) (good_trans (FullSem.good_of_checks303 40867 128 Zimin.F42.Z3Tree.Checks.N19_40867.chunk_checked : Good rows303 tails303 40867 40995) (good_trans (FullSem.good_of_checks303 40995 128 Zimin.F42.Z3Tree.Checks.N19_40995.chunk_checked : Good rows303 tails303 40995 41123) (good_trans (FullSem.good_of_checks303 41123 128 Zimin.F42.Z3Tree.Checks.N19_41123.chunk_checked : Good rows303 tails303 41123 41251) (good_trans (FullSem.good_of_checks303 41251 128 Zimin.F42.Z3Tree.Checks.N19_41251.chunk_checked : Good rows303 tails303 41251 41379) (good_trans (FullSem.good_of_checks303 41379 128 Zimin.F42.Z3Tree.Checks.N19_41379.chunk_checked : Good rows303 tails303 41379 41507) (good_trans (FullSem.good_of_checks303 41507 128 Zimin.F42.Z3Tree.Checks.N19_41507.chunk_checked : Good rows303 tails303 41507 41635) (good_trans (FullSem.good_of_checks303 41635 128 Zimin.F42.Z3Tree.Checks.N19_41635.chunk_checked : Good rows303 tails303 41635 41763) (good_trans (FullSem.good_of_checks303 41763 128 Zimin.F42.Z3Tree.Checks.N19_41763.chunk_checked : Good rows303 tails303 41763 41891) (good_trans (FullSem.good_of_checks303 41891 128 Zimin.F42.Z3Tree.Checks.N19_41891.chunk_checked : Good rows303 tails303 41891 42019) (good_trans (FullSem.good_of_checks303 42019 128 Zimin.F42.Z3Tree.Checks.N19_42019.chunk_checked : Good rows303 tails303 42019 42147) (good_trans (FullSem.good_of_checks303 42147 128 Zimin.F42.Z3Tree.Checks.N19_42147.chunk_checked : Good rows303 tails303 42147 42275) (good_trans (FullSem.good_of_checks303 42275 128 Zimin.F42.Z3Tree.Checks.N19_42275.chunk_checked : Good rows303 tails303 42275 42403) (good_trans (FullSem.good_of_checks303 42403 128 Zimin.F42.Z3Tree.Checks.N19_42403.chunk_checked : Good rows303 tails303 42403 42531) (good_trans (FullSem.good_of_checks303 42531 128 Zimin.F42.Z3Tree.Checks.N19_42531.chunk_checked : Good rows303 tails303 42531 42659) (good_trans (FullSem.good_of_checks303 42659 128 Zimin.F42.Z3Tree.Checks.N19_42659.chunk_checked : Good rows303 tails303 42659 42787) (good_trans (FullSem.good_of_checks303 42787 128 Zimin.F42.Z3Tree.Checks.N19_42787.chunk_checked : Good rows303 tails303 42787 42915) (good_trans (FullSem.good_of_checks303 42915 128 Zimin.F42.Z3Tree.Checks.N19_42915.chunk_checked : Good rows303 tails303 42915 43043) (good_trans (FullSem.good_of_checks303 43043 128 Zimin.F42.Z3Tree.Checks.N19_43043.chunk_checked : Good rows303 tails303 43043 43171) (good_trans (FullSem.good_of_checks303 43171 128 Zimin.F42.Z3Tree.Checks.N19_43171.chunk_checked : Good rows303 tails303 43171 43299) (good_trans (FullSem.good_of_checks303 43299 128 Zimin.F42.Z3Tree.Checks.N19_43299.chunk_checked : Good rows303 tails303 43299 43427) (FullSem.good_of_checks303 43427 128 Zimin.F42.Z3Tree.Checks.N19_43427.chunk_checked : Good rows303 tails303 43427 43555)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN19_1
