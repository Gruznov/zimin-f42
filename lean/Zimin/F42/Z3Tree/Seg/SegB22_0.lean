import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B21_54811
import Zimin.F42.Z3Tree.Checks.B21_54875
import Zimin.F42.Z3Tree.Checks.B21_54939
import Zimin.F42.Z3Tree.Checks.B21_55003
import Zimin.F42.Z3Tree.Checks.B21_55067
import Zimin.F42.Z3Tree.Checks.B21_55131
import Zimin.F42.Z3Tree.Checks.B21_55195
import Zimin.F42.Z3Tree.Checks.B21_55259
import Zimin.F42.Z3Tree.Checks.B21_55323
import Zimin.F42.Z3Tree.Checks.B21_55387
import Zimin.F42.Z3Tree.Checks.B21_55451
import Zimin.F42.Z3Tree.Checks.B21_55515
import Zimin.F42.Z3Tree.Checks.B21_55579
import Zimin.F42.Z3Tree.Checks.B21_55643
import Zimin.F42.Z3Tree.Checks.B21_55707
import Zimin.F42.Z3Tree.Checks.B21_55771
import Zimin.F42.Z3Tree.Checks.B21_55835
import Zimin.F42.Z3Tree.Checks.B21_55899
import Zimin.F42.Z3Tree.Checks.B21_55963
import Zimin.F42.Z3Tree.Checks.B21_56027
import Zimin.F42.Z3Tree.Checks.B21_56091
import Zimin.F42.Z3Tree.Checks.B21_56155
import Zimin.F42.Z3Tree.Checks.B21_56219
import Zimin.F42.Z3Tree.Checks.B21_56283

/-!
# Full tree — segment `SegB22_0` (length 22): the checked branches of the parents 54811 … 56346, live children below 68187

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB22_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 68187 54811 56347 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B21_54811.chunk_sem : ISem 68187 54811 54875) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_54875.chunk_sem : ISem 68187 54875 54939) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_54939.chunk_sem : ISem 68187 54939 55003) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55003.chunk_sem : ISem 68187 55003 55067) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55067.chunk_sem : ISem 68187 55067 55131) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55131.chunk_sem : ISem 68187 55131 55195) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55195.chunk_sem : ISem 68187 55195 55259) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55259.chunk_sem : ISem 68187 55259 55323) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55323.chunk_sem : ISem 68187 55323 55387) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55387.chunk_sem : ISem 68187 55387 55451) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55451.chunk_sem : ISem 68187 55451 55515) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55515.chunk_sem : ISem 68187 55515 55579) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55579.chunk_sem : ISem 68187 55579 55643) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55643.chunk_sem : ISem 68187 55643 55707) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55707.chunk_sem : ISem 68187 55707 55771) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55771.chunk_sem : ISem 68187 55771 55835) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55835.chunk_sem : ISem 68187 55835 55899) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55899.chunk_sem : ISem 68187 55899 55963) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_55963.chunk_sem : ISem 68187 55963 56027) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56027.chunk_sem : ISem 68187 56027 56091) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56091.chunk_sem : ISem 68187 56091 56155) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56155.chunk_sem : ISem 68187 56155 56219) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56219.chunk_sem : ISem 68187 56219 56283) (Zimin.F42.Z3Tree.Checks.B21_56283.chunk_sem : ISem 68187 56283 56347)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB22_0
