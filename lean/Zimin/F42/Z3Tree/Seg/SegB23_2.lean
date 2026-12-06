import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B22_65347
import Zimin.F42.Z3Tree.Checks.B22_65411
import Zimin.F42.Z3Tree.Checks.B22_65475
import Zimin.F42.Z3Tree.Checks.B22_65539
import Zimin.F42.Z3Tree.Checks.B22_65603
import Zimin.F42.Z3Tree.Checks.B22_65667
import Zimin.F42.Z3Tree.Checks.B22_65731
import Zimin.F42.Z3Tree.Checks.B22_65795
import Zimin.F42.Z3Tree.Checks.B22_65859
import Zimin.F42.Z3Tree.Checks.B22_65923
import Zimin.F42.Z3Tree.Checks.B22_65987
import Zimin.F42.Z3Tree.Checks.B22_66051
import Zimin.F42.Z3Tree.Checks.B22_66115
import Zimin.F42.Z3Tree.Checks.B22_66179
import Zimin.F42.Z3Tree.Checks.B22_66243
import Zimin.F42.Z3Tree.Checks.B22_66307
import Zimin.F42.Z3Tree.Checks.B22_66371
import Zimin.F42.Z3Tree.Checks.B22_66435
import Zimin.F42.Z3Tree.Checks.B22_66499
import Zimin.F42.Z3Tree.Checks.B22_66563
import Zimin.F42.Z3Tree.Checks.B22_66627
import Zimin.F42.Z3Tree.Checks.B22_66691
import Zimin.F42.Z3Tree.Checks.B22_66755
import Zimin.F42.Z3Tree.Checks.B22_66819

/-!
# Full tree — segment `SegB23_2` (length 23): the checked branches of the parents 65347 … 66882, live children below 72391

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB23_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 72391 65347 66883 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B22_65347.chunk_sem : ISem 72391 65347 65411) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65411.chunk_sem : ISem 72391 65411 65475) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65475.chunk_sem : ISem 72391 65475 65539) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65539.chunk_sem : ISem 72391 65539 65603) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65603.chunk_sem : ISem 72391 65603 65667) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65667.chunk_sem : ISem 72391 65667 65731) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65731.chunk_sem : ISem 72391 65731 65795) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65795.chunk_sem : ISem 72391 65795 65859) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65859.chunk_sem : ISem 72391 65859 65923) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65923.chunk_sem : ISem 72391 65923 65987) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65987.chunk_sem : ISem 72391 65987 66051) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66051.chunk_sem : ISem 72391 66051 66115) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66115.chunk_sem : ISem 72391 66115 66179) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66179.chunk_sem : ISem 72391 66179 66243) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66243.chunk_sem : ISem 72391 66243 66307) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66307.chunk_sem : ISem 72391 66307 66371) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66371.chunk_sem : ISem 72391 66371 66435) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66435.chunk_sem : ISem 72391 66435 66499) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66499.chunk_sem : ISem 72391 66499 66563) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66563.chunk_sem : ISem 72391 66563 66627) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66627.chunk_sem : ISem 72391 66627 66691) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66691.chunk_sem : ISem 72391 66691 66755) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66755.chunk_sem : ISem 72391 66755 66819) (Zimin.F42.Z3Tree.Checks.B22_66819.chunk_sem : ISem 72391 66819 66883)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB23_2
