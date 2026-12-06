import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Branch24
import Zimin.F42.Z3Tree.Checks.B23_68219
import Zimin.F42.Z3Tree.Checks.B23_68283
import Zimin.F42.Z3Tree.Checks.B23_68347
import Zimin.F42.Z3Tree.Checks.B23_68411
import Zimin.F42.Z3Tree.Checks.B23_68475
import Zimin.F42.Z3Tree.Checks.B23_68539
import Zimin.F42.Z3Tree.Checks.B23_68603
import Zimin.F42.Z3Tree.Checks.B23_68667
import Zimin.F42.Z3Tree.Checks.B23_68731
import Zimin.F42.Z3Tree.Checks.B23_68795
import Zimin.F42.Z3Tree.Checks.B23_68859
import Zimin.F42.Z3Tree.Checks.B23_68923
import Zimin.F42.Z3Tree.Checks.B23_68987
import Zimin.F42.Z3Tree.Checks.B23_69051
import Zimin.F42.Z3Tree.Checks.B23_69115
import Zimin.F42.Z3Tree.Checks.B23_69179
import Zimin.F42.Z3Tree.Checks.B23_69243
import Zimin.F42.Z3Tree.Checks.B23_69307
import Zimin.F42.Z3Tree.Checks.B23_69371
import Zimin.F42.Z3Tree.Checks.B23_69435
import Zimin.F42.Z3Tree.Checks.B23_69499
import Zimin.F42.Z3Tree.Checks.B23_69563
import Zimin.F42.Z3Tree.Checks.B23_69627
import Zimin.F42.Z3Tree.Checks.B23_69691

/-!
# Full tree — segment `SegB24_0` (length 24): the checked branches of the parents 68187 … 69754, live children below 75037

The interval of 24 check modules and `Branch24`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB24_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 75037 68187 69755 :=
  isem_trans (isem_of_brOkKN 75037 68187 32 Zimin.F42.Z3Full.Checks.Branch24.chunk_checked : ISem 75037 68187 68219) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68219.chunk_sem : ISem 75037 68219 68283) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68283.chunk_sem : ISem 75037 68283 68347) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68347.chunk_sem : ISem 75037 68347 68411) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68411.chunk_sem : ISem 75037 68411 68475) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68475.chunk_sem : ISem 75037 68475 68539) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68539.chunk_sem : ISem 75037 68539 68603) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68603.chunk_sem : ISem 75037 68603 68667) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68667.chunk_sem : ISem 75037 68667 68731) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68731.chunk_sem : ISem 75037 68731 68795) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68795.chunk_sem : ISem 75037 68795 68859) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68859.chunk_sem : ISem 75037 68859 68923) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68923.chunk_sem : ISem 75037 68923 68987) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_68987.chunk_sem : ISem 75037 68987 69051) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69051.chunk_sem : ISem 75037 69051 69115) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69115.chunk_sem : ISem 75037 69115 69179) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69179.chunk_sem : ISem 75037 69179 69243) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69243.chunk_sem : ISem 75037 69243 69307) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69307.chunk_sem : ISem 75037 69307 69371) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69371.chunk_sem : ISem 75037 69371 69435) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69435.chunk_sem : ISem 75037 69435 69499) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69499.chunk_sem : ISem 75037 69499 69563) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69563.chunk_sem : ISem 75037 69563 69627) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69627.chunk_sem : ISem 75037 69627 69691) (Zimin.F42.Z3Tree.Checks.B23_69691.chunk_sem : ISem 75037 69691 69755))))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB24_0
