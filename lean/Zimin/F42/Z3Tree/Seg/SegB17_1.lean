import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B16_18187
import Zimin.F42.Z3Tree.Checks.B16_18315
import Zimin.F42.Z3Tree.Checks.B16_18443
import Zimin.F42.Z3Tree.Checks.B16_18571
import Zimin.F42.Z3Tree.Checks.B16_18699
import Zimin.F42.Z3Tree.Checks.B16_18827
import Zimin.F42.Z3Tree.Checks.B16_18955
import Zimin.F42.Z3Tree.Checks.B16_19083
import Zimin.F42.Z3Tree.Checks.B16_19211
import Zimin.F42.Z3Tree.Checks.B16_19339
import Zimin.F42.Z3Tree.Checks.B16_19467
import Zimin.F42.Z3Tree.Checks.B16_19595
import Zimin.F42.Z3Tree.Checks.B16_19723
import Zimin.F42.Z3Tree.Checks.B16_19851
import Zimin.F42.Z3Tree.Checks.B16_19979
import Zimin.F42.Z3Tree.Checks.B16_20107
import Zimin.F42.Z3Tree.Checks.B16_20235
import Zimin.F42.Z3Tree.Checks.B16_20363
import Zimin.F42.Z3Tree.Checks.B16_20491
import Zimin.F42.Z3Tree.Checks.B16_20619
import Zimin.F42.Z3Tree.Checks.B16_20747
import Zimin.F42.Z3Tree.Checks.B16_20875
import Zimin.F42.Z3Tree.Checks.B16_21003
import Zimin.F42.Z3Tree.Checks.B16_21131

/-!
# Full tree — segment `SegB17_1` (length 17): the checked branches of the parents 18187 … 21258, live children below 28897

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB17_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 28897 18187 21259 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B16_18187.chunk_sem : ISem 28897 18187 18315) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_18315.chunk_sem : ISem 28897 18315 18443) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_18443.chunk_sem : ISem 28897 18443 18571) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_18571.chunk_sem : ISem 28897 18571 18699) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_18699.chunk_sem : ISem 28897 18699 18827) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_18827.chunk_sem : ISem 28897 18827 18955) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_18955.chunk_sem : ISem 28897 18955 19083) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19083.chunk_sem : ISem 28897 19083 19211) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19211.chunk_sem : ISem 28897 19211 19339) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19339.chunk_sem : ISem 28897 19339 19467) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19467.chunk_sem : ISem 28897 19467 19595) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19595.chunk_sem : ISem 28897 19595 19723) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19723.chunk_sem : ISem 28897 19723 19851) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19851.chunk_sem : ISem 28897 19851 19979) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_19979.chunk_sem : ISem 28897 19979 20107) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_20107.chunk_sem : ISem 28897 20107 20235) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_20235.chunk_sem : ISem 28897 20235 20363) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_20363.chunk_sem : ISem 28897 20363 20491) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_20491.chunk_sem : ISem 28897 20491 20619) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_20619.chunk_sem : ISem 28897 20619 20747) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_20747.chunk_sem : ISem 28897 20747 20875) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_20875.chunk_sem : ISem 28897 20875 21003) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_21003.chunk_sem : ISem 28897 21003 21131) (Zimin.F42.Z3Tree.Checks.B16_21131.chunk_sem : ISem 28897 21131 21259)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB17_1
