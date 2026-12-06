import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B13_04219
import Zimin.F42.Z3Tree.Checks.B13_04347
import Zimin.F42.Z3Tree.Checks.B13_04475
import Zimin.F42.Z3Tree.Checks.B13_04603
import Zimin.F42.Z3Tree.Checks.B13_04731
import Zimin.F42.Z3Tree.Checks.B13_04859
import Zimin.F42.Z3Tree.Checks.B13_04987
import Zimin.F42.Z3Tree.Checks.B13_05115
import Zimin.F42.Z3Tree.Checks.B13_05243
import Zimin.F42.Z3Tree.Checks.B13_05371
import Zimin.F42.Z3Tree.Checks.B13_05499
import Zimin.F42.Z3Tree.Checks.B13_05627
import Zimin.F42.Z3Tree.Checks.B13_05755
import Zimin.F42.Z3Tree.Checks.B13_05883
import Zimin.F42.Z3Tree.Checks.B13_06011
import Zimin.F42.Z3Tree.Checks.B13_06139
import Zimin.F42.Z3Tree.Checks.B13_06267
import Zimin.F42.Z3Tree.Checks.B13_06395
import Zimin.F42.Z3Tree.Checks.B13_06523
import Zimin.F42.Z3Tree.Checks.B13_06651

/-!
# Full tree — segment `SegB14_0` (length 14): the checked branches of the parents 4219 … 6702, live children below 10263

The interval of 20 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB14_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 10263 4219 6703 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B13_04219.chunk_sem : ISem 10263 4219 4347) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_04347.chunk_sem : ISem 10263 4347 4475) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_04475.chunk_sem : ISem 10263 4475 4603) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_04603.chunk_sem : ISem 10263 4603 4731) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_04731.chunk_sem : ISem 10263 4731 4859) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_04859.chunk_sem : ISem 10263 4859 4987) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_04987.chunk_sem : ISem 10263 4987 5115) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_05115.chunk_sem : ISem 10263 5115 5243) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_05243.chunk_sem : ISem 10263 5243 5371) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_05371.chunk_sem : ISem 10263 5371 5499) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_05499.chunk_sem : ISem 10263 5499 5627) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_05627.chunk_sem : ISem 10263 5627 5755) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_05755.chunk_sem : ISem 10263 5755 5883) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_05883.chunk_sem : ISem 10263 5883 6011) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_06011.chunk_sem : ISem 10263 6011 6139) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_06139.chunk_sem : ISem 10263 6139 6267) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_06267.chunk_sem : ISem 10263 6267 6395) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_06395.chunk_sem : ISem 10263 6395 6523) (isem_trans (Zimin.F42.Z3Tree.Checks.B13_06523.chunk_sem : ISem 10263 6523 6651) (Zimin.F42.Z3Tree.Checks.B13_06651.chunk_sem : ISem 10263 6651 6703)))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB14_0
