import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B23_71291
import Zimin.F42.Z3Tree.Checks.B23_71355
import Zimin.F42.Z3Tree.Checks.B23_71419
import Zimin.F42.Z3Tree.Checks.B23_71483
import Zimin.F42.Z3Tree.Checks.B23_71547
import Zimin.F42.Z3Tree.Checks.B23_71611
import Zimin.F42.Z3Tree.Checks.B23_71675
import Zimin.F42.Z3Tree.Checks.B23_71739
import Zimin.F42.Z3Tree.Checks.B23_71803
import Zimin.F42.Z3Tree.Checks.B23_71867
import Zimin.F42.Z3Tree.Checks.B23_71931
import Zimin.F42.Z3Tree.Checks.B23_71995
import Zimin.F42.Z3Tree.Checks.B23_72059
import Zimin.F42.Z3Tree.Checks.B23_72123
import Zimin.F42.Z3Tree.Checks.B23_72187
import Zimin.F42.Z3Tree.Checks.B23_72251
import Zimin.F42.Z3Tree.Checks.B23_72315
import Zimin.F42.Z3Tree.Checks.B23_72379

/-!
# Full tree — segment `SegB24_2` (length 24): the checked branches of the parents 71291 … 72390, live children below 75037

The interval of 18 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB24_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 75037 71291 72391 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B23_71291.chunk_sem : ISem 75037 71291 71355) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71355.chunk_sem : ISem 75037 71355 71419) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71419.chunk_sem : ISem 75037 71419 71483) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71483.chunk_sem : ISem 75037 71483 71547) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71547.chunk_sem : ISem 75037 71547 71611) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71611.chunk_sem : ISem 75037 71611 71675) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71675.chunk_sem : ISem 75037 71675 71739) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71739.chunk_sem : ISem 75037 71739 71803) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71803.chunk_sem : ISem 75037 71803 71867) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71867.chunk_sem : ISem 75037 71867 71931) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71931.chunk_sem : ISem 75037 71931 71995) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71995.chunk_sem : ISem 75037 71995 72059) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_72059.chunk_sem : ISem 75037 72059 72123) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_72123.chunk_sem : ISem 75037 72123 72187) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_72187.chunk_sem : ISem 75037 72187 72251) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_72251.chunk_sem : ISem 75037 72251 72315) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_72315.chunk_sem : ISem 75037 72315 72379) (Zimin.F42.Z3Tree.Checks.B23_72379.chunk_sem : ISem 75037 72379 72391)))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB24_2
