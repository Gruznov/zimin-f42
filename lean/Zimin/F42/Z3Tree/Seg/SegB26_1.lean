import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B25_75805
import Zimin.F42.Z3Tree.Checks.B25_75837
import Zimin.F42.Z3Tree.Checks.B25_75869
import Zimin.F42.Z3Tree.Checks.B25_75901
import Zimin.F42.Z3Tree.Checks.B25_75933
import Zimin.F42.Z3Tree.Checks.B25_75965
import Zimin.F42.Z3Tree.Checks.B25_75997
import Zimin.F42.Z3Tree.Checks.B25_76029
import Zimin.F42.Z3Tree.Checks.B25_76061
import Zimin.F42.Z3Tree.Checks.B25_76093
import Zimin.F42.Z3Tree.Checks.B25_76125
import Zimin.F42.Z3Tree.Checks.B25_76157
import Zimin.F42.Z3Tree.Checks.B25_76189
import Zimin.F42.Z3Tree.Checks.B25_76221
import Zimin.F42.Z3Tree.Checks.B25_76253
import Zimin.F42.Z3Tree.Checks.B25_76285
import Zimin.F42.Z3Tree.Checks.B25_76317
import Zimin.F42.Z3Tree.Checks.B25_76349
import Zimin.F42.Z3Tree.Checks.B25_76381
import Zimin.F42.Z3Tree.Checks.B25_76413
import Zimin.F42.Z3Tree.Checks.B25_76445

/-!
# Full tree — segment `SegB26_1` (length 26): the checked branches of the parents 75805 … 76468, live children below 77109

The interval of 21 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB26_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 77109 75805 76469 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B25_75805.chunk_sem : ISem 77109 75805 75837) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75837.chunk_sem : ISem 77109 75837 75869) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75869.chunk_sem : ISem 77109 75869 75901) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75901.chunk_sem : ISem 77109 75901 75933) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75933.chunk_sem : ISem 77109 75933 75965) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75965.chunk_sem : ISem 77109 75965 75997) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75997.chunk_sem : ISem 77109 75997 76029) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76029.chunk_sem : ISem 77109 76029 76061) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76061.chunk_sem : ISem 77109 76061 76093) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76093.chunk_sem : ISem 77109 76093 76125) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76125.chunk_sem : ISem 77109 76125 76157) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76157.chunk_sem : ISem 77109 76157 76189) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76189.chunk_sem : ISem 77109 76189 76221) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76221.chunk_sem : ISem 77109 76221 76253) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76253.chunk_sem : ISem 77109 76253 76285) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76285.chunk_sem : ISem 77109 76285 76317) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76317.chunk_sem : ISem 77109 76317 76349) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76349.chunk_sem : ISem 77109 76349 76381) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76381.chunk_sem : ISem 77109 76381 76413) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_76413.chunk_sem : ISem 77109 76413 76445) (Zimin.F42.Z3Tree.Checks.B25_76445.chunk_sem : ISem 77109 76445 76469))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB26_1
