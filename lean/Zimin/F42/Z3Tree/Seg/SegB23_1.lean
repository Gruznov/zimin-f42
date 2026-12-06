import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B22_63811
import Zimin.F42.Z3Tree.Checks.B22_63875
import Zimin.F42.Z3Tree.Checks.B22_63939
import Zimin.F42.Z3Tree.Checks.B22_64003
import Zimin.F42.Z3Tree.Checks.B22_64067
import Zimin.F42.Z3Tree.Checks.B22_64131
import Zimin.F42.Z3Tree.Checks.B22_64195
import Zimin.F42.Z3Tree.Checks.B22_64259
import Zimin.F42.Z3Tree.Checks.B22_64323
import Zimin.F42.Z3Tree.Checks.B22_64387
import Zimin.F42.Z3Tree.Checks.B22_64451
import Zimin.F42.Z3Tree.Checks.B22_64515
import Zimin.F42.Z3Tree.Checks.B22_64579
import Zimin.F42.Z3Tree.Checks.B22_64643
import Zimin.F42.Z3Tree.Checks.B22_64707
import Zimin.F42.Z3Tree.Checks.B22_64771
import Zimin.F42.Z3Tree.Checks.B22_64835
import Zimin.F42.Z3Tree.Checks.B22_64899
import Zimin.F42.Z3Tree.Checks.B22_64963
import Zimin.F42.Z3Tree.Checks.B22_65027
import Zimin.F42.Z3Tree.Checks.B22_65091
import Zimin.F42.Z3Tree.Checks.B22_65155
import Zimin.F42.Z3Tree.Checks.B22_65219
import Zimin.F42.Z3Tree.Checks.B22_65283

/-!
# Full tree — segment `SegB23_1` (length 23): the checked branches of the parents 63811 … 65346, live children below 72391

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB23_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 72391 63811 65347 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B22_63811.chunk_sem : ISem 72391 63811 63875) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63875.chunk_sem : ISem 72391 63875 63939) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63939.chunk_sem : ISem 72391 63939 64003) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64003.chunk_sem : ISem 72391 64003 64067) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64067.chunk_sem : ISem 72391 64067 64131) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64131.chunk_sem : ISem 72391 64131 64195) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64195.chunk_sem : ISem 72391 64195 64259) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64259.chunk_sem : ISem 72391 64259 64323) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64323.chunk_sem : ISem 72391 64323 64387) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64387.chunk_sem : ISem 72391 64387 64451) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64451.chunk_sem : ISem 72391 64451 64515) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64515.chunk_sem : ISem 72391 64515 64579) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64579.chunk_sem : ISem 72391 64579 64643) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64643.chunk_sem : ISem 72391 64643 64707) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64707.chunk_sem : ISem 72391 64707 64771) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64771.chunk_sem : ISem 72391 64771 64835) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64835.chunk_sem : ISem 72391 64835 64899) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64899.chunk_sem : ISem 72391 64899 64963) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_64963.chunk_sem : ISem 72391 64963 65027) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65027.chunk_sem : ISem 72391 65027 65091) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65091.chunk_sem : ISem 72391 65091 65155) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65155.chunk_sem : ISem 72391 65155 65219) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_65219.chunk_sem : ISem 72391 65219 65283) (Zimin.F42.Z3Tree.Checks.B22_65283.chunk_sem : ISem 72391 65283 65347)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB23_1
