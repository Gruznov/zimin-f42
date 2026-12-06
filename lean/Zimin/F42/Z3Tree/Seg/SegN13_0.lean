import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N13_04219
import Zimin.F42.Z3Tree.Checks.N13_04347
import Zimin.F42.Z3Tree.Checks.N13_04475
import Zimin.F42.Z3Tree.Checks.N13_04603
import Zimin.F42.Z3Tree.Checks.N13_04731
import Zimin.F42.Z3Tree.Checks.N13_04859
import Zimin.F42.Z3Tree.Checks.N13_04987
import Zimin.F42.Z3Tree.Checks.N13_05115
import Zimin.F42.Z3Tree.Checks.N13_05243
import Zimin.F42.Z3Tree.Checks.N13_05371
import Zimin.F42.Z3Tree.Checks.N13_05499
import Zimin.F42.Z3Tree.Checks.N13_05627
import Zimin.F42.Z3Tree.Checks.N13_05755
import Zimin.F42.Z3Tree.Checks.N13_05883
import Zimin.F42.Z3Tree.Checks.N13_06011
import Zimin.F42.Z3Tree.Checks.N13_06139
import Zimin.F42.Z3Tree.Checks.N13_06267
import Zimin.F42.Z3Tree.Checks.N13_06395
import Zimin.F42.Z3Tree.Checks.N13_06523
import Zimin.F42.Z3Tree.Checks.N13_06651

/-!
# Full tree — segment `SegN13_0` (length 13): `node` on the IDs 4219 … 6702

The interval of 20 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN13_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 4219 6703 :=
  good_trans (FullSem.good_of_checks303 4219 128 Zimin.F42.Z3Tree.Checks.N13_04219.chunk_checked : Good rows303 tails303 4219 4347) (good_trans (FullSem.good_of_checks303 4347 128 Zimin.F42.Z3Tree.Checks.N13_04347.chunk_checked : Good rows303 tails303 4347 4475) (good_trans (FullSem.good_of_checks303 4475 128 Zimin.F42.Z3Tree.Checks.N13_04475.chunk_checked : Good rows303 tails303 4475 4603) (good_trans (FullSem.good_of_checks303 4603 128 Zimin.F42.Z3Tree.Checks.N13_04603.chunk_checked : Good rows303 tails303 4603 4731) (good_trans (FullSem.good_of_checks303 4731 128 Zimin.F42.Z3Tree.Checks.N13_04731.chunk_checked : Good rows303 tails303 4731 4859) (good_trans (FullSem.good_of_checks303 4859 128 Zimin.F42.Z3Tree.Checks.N13_04859.chunk_checked : Good rows303 tails303 4859 4987) (good_trans (FullSem.good_of_checks303 4987 128 Zimin.F42.Z3Tree.Checks.N13_04987.chunk_checked : Good rows303 tails303 4987 5115) (good_trans (FullSem.good_of_checks303 5115 128 Zimin.F42.Z3Tree.Checks.N13_05115.chunk_checked : Good rows303 tails303 5115 5243) (good_trans (FullSem.good_of_checks303 5243 128 Zimin.F42.Z3Tree.Checks.N13_05243.chunk_checked : Good rows303 tails303 5243 5371) (good_trans (FullSem.good_of_checks303 5371 128 Zimin.F42.Z3Tree.Checks.N13_05371.chunk_checked : Good rows303 tails303 5371 5499) (good_trans (FullSem.good_of_checks303 5499 128 Zimin.F42.Z3Tree.Checks.N13_05499.chunk_checked : Good rows303 tails303 5499 5627) (good_trans (FullSem.good_of_checks303 5627 128 Zimin.F42.Z3Tree.Checks.N13_05627.chunk_checked : Good rows303 tails303 5627 5755) (good_trans (FullSem.good_of_checks303 5755 128 Zimin.F42.Z3Tree.Checks.N13_05755.chunk_checked : Good rows303 tails303 5755 5883) (good_trans (FullSem.good_of_checks303 5883 128 Zimin.F42.Z3Tree.Checks.N13_05883.chunk_checked : Good rows303 tails303 5883 6011) (good_trans (FullSem.good_of_checks303 6011 128 Zimin.F42.Z3Tree.Checks.N13_06011.chunk_checked : Good rows303 tails303 6011 6139) (good_trans (FullSem.good_of_checks303 6139 128 Zimin.F42.Z3Tree.Checks.N13_06139.chunk_checked : Good rows303 tails303 6139 6267) (good_trans (FullSem.good_of_checks303 6267 128 Zimin.F42.Z3Tree.Checks.N13_06267.chunk_checked : Good rows303 tails303 6267 6395) (good_trans (FullSem.good_of_checks303 6395 128 Zimin.F42.Z3Tree.Checks.N13_06395.chunk_checked : Good rows303 tails303 6395 6523) (good_trans (FullSem.good_of_checks303 6523 128 Zimin.F42.Z3Tree.Checks.N13_06523.chunk_checked : Good rows303 tails303 6523 6651) (FullSem.good_of_checks303 6651 52 Zimin.F42.Z3Tree.Checks.N13_06651.chunk_checked : Good rows303 tails303 6651 6703)))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN13_0
