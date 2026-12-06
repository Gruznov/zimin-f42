import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N19_43555
import Zimin.F42.Z3Tree.Checks.N19_43683
import Zimin.F42.Z3Tree.Checks.N19_43811
import Zimin.F42.Z3Tree.Checks.N19_43939
import Zimin.F42.Z3Tree.Checks.N19_44067
import Zimin.F42.Z3Tree.Checks.N19_44195
import Zimin.F42.Z3Tree.Checks.N19_44323
import Zimin.F42.Z3Tree.Checks.N19_44451
import Zimin.F42.Z3Tree.Checks.N19_44579
import Zimin.F42.Z3Tree.Checks.N19_44707
import Zimin.F42.Z3Tree.Checks.N19_44835
import Zimin.F42.Z3Tree.Checks.N19_44963
import Zimin.F42.Z3Tree.Checks.N19_45091
import Zimin.F42.Z3Tree.Checks.N19_45219
import Zimin.F42.Z3Tree.Checks.N19_45347
import Zimin.F42.Z3Tree.Checks.N19_45475
import Zimin.F42.Z3Tree.Checks.N19_45603
import Zimin.F42.Z3Tree.Checks.N19_45731
import Zimin.F42.Z3Tree.Checks.N19_45859
import Zimin.F42.Z3Tree.Checks.N19_45987
import Zimin.F42.Z3Tree.Checks.N19_46115
import Zimin.F42.Z3Tree.Checks.N19_46243

/-!
# Full tree — segment `SegN19_2` (length 19): `node` on the IDs 43555 … 46290

The interval of 22 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN19_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 43555 46291 :=
  good_trans (FullSem.good_of_checks303 43555 128 Zimin.F42.Z3Tree.Checks.N19_43555.chunk_checked : Good rows303 tails303 43555 43683) (good_trans (FullSem.good_of_checks303 43683 128 Zimin.F42.Z3Tree.Checks.N19_43683.chunk_checked : Good rows303 tails303 43683 43811) (good_trans (FullSem.good_of_checks303 43811 128 Zimin.F42.Z3Tree.Checks.N19_43811.chunk_checked : Good rows303 tails303 43811 43939) (good_trans (FullSem.good_of_checks303 43939 128 Zimin.F42.Z3Tree.Checks.N19_43939.chunk_checked : Good rows303 tails303 43939 44067) (good_trans (FullSem.good_of_checks303 44067 128 Zimin.F42.Z3Tree.Checks.N19_44067.chunk_checked : Good rows303 tails303 44067 44195) (good_trans (FullSem.good_of_checks303 44195 128 Zimin.F42.Z3Tree.Checks.N19_44195.chunk_checked : Good rows303 tails303 44195 44323) (good_trans (FullSem.good_of_checks303 44323 128 Zimin.F42.Z3Tree.Checks.N19_44323.chunk_checked : Good rows303 tails303 44323 44451) (good_trans (FullSem.good_of_checks303 44451 128 Zimin.F42.Z3Tree.Checks.N19_44451.chunk_checked : Good rows303 tails303 44451 44579) (good_trans (FullSem.good_of_checks303 44579 128 Zimin.F42.Z3Tree.Checks.N19_44579.chunk_checked : Good rows303 tails303 44579 44707) (good_trans (FullSem.good_of_checks303 44707 128 Zimin.F42.Z3Tree.Checks.N19_44707.chunk_checked : Good rows303 tails303 44707 44835) (good_trans (FullSem.good_of_checks303 44835 128 Zimin.F42.Z3Tree.Checks.N19_44835.chunk_checked : Good rows303 tails303 44835 44963) (good_trans (FullSem.good_of_checks303 44963 128 Zimin.F42.Z3Tree.Checks.N19_44963.chunk_checked : Good rows303 tails303 44963 45091) (good_trans (FullSem.good_of_checks303 45091 128 Zimin.F42.Z3Tree.Checks.N19_45091.chunk_checked : Good rows303 tails303 45091 45219) (good_trans (FullSem.good_of_checks303 45219 128 Zimin.F42.Z3Tree.Checks.N19_45219.chunk_checked : Good rows303 tails303 45219 45347) (good_trans (FullSem.good_of_checks303 45347 128 Zimin.F42.Z3Tree.Checks.N19_45347.chunk_checked : Good rows303 tails303 45347 45475) (good_trans (FullSem.good_of_checks303 45475 128 Zimin.F42.Z3Tree.Checks.N19_45475.chunk_checked : Good rows303 tails303 45475 45603) (good_trans (FullSem.good_of_checks303 45603 128 Zimin.F42.Z3Tree.Checks.N19_45603.chunk_checked : Good rows303 tails303 45603 45731) (good_trans (FullSem.good_of_checks303 45731 128 Zimin.F42.Z3Tree.Checks.N19_45731.chunk_checked : Good rows303 tails303 45731 45859) (good_trans (FullSem.good_of_checks303 45859 128 Zimin.F42.Z3Tree.Checks.N19_45859.chunk_checked : Good rows303 tails303 45859 45987) (good_trans (FullSem.good_of_checks303 45987 128 Zimin.F42.Z3Tree.Checks.N19_45987.chunk_checked : Good rows303 tails303 45987 46115) (good_trans (FullSem.good_of_checks303 46115 128 Zimin.F42.Z3Tree.Checks.N19_46115.chunk_checked : Good rows303 tails303 46115 46243) (FullSem.good_of_checks303 46243 48 Zimin.F42.Z3Tree.Checks.N19_46243.chunk_checked : Good rows303 tails303 46243 46291)))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN19_2
