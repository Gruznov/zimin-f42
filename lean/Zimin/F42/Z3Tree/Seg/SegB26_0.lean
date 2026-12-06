import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B25_75037
import Zimin.F42.Z3Tree.Checks.B25_75069
import Zimin.F42.Z3Tree.Checks.B25_75101
import Zimin.F42.Z3Tree.Checks.B25_75133
import Zimin.F42.Z3Tree.Checks.B25_75165
import Zimin.F42.Z3Tree.Checks.B25_75197
import Zimin.F42.Z3Tree.Checks.B25_75229
import Zimin.F42.Z3Tree.Checks.B25_75261
import Zimin.F42.Z3Tree.Checks.B25_75293
import Zimin.F42.Z3Tree.Checks.B25_75325
import Zimin.F42.Z3Tree.Checks.B25_75357
import Zimin.F42.Z3Tree.Checks.B25_75389
import Zimin.F42.Z3Tree.Checks.B25_75421
import Zimin.F42.Z3Tree.Checks.B25_75453
import Zimin.F42.Z3Tree.Checks.B25_75485
import Zimin.F42.Z3Tree.Checks.B25_75517
import Zimin.F42.Z3Tree.Checks.B25_75549
import Zimin.F42.Z3Tree.Checks.B25_75581
import Zimin.F42.Z3Tree.Checks.B25_75613
import Zimin.F42.Z3Tree.Checks.B25_75645
import Zimin.F42.Z3Tree.Checks.B25_75677
import Zimin.F42.Z3Tree.Checks.B25_75709
import Zimin.F42.Z3Tree.Checks.B25_75741
import Zimin.F42.Z3Tree.Checks.B25_75773

/-!
# Full tree — segment `SegB26_0` (length 26): the checked branches of the parents 75037 … 75804, live children below 77109

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB26_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 77109 75037 75805 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B25_75037.chunk_sem : ISem 77109 75037 75069) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75069.chunk_sem : ISem 77109 75069 75101) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75101.chunk_sem : ISem 77109 75101 75133) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75133.chunk_sem : ISem 77109 75133 75165) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75165.chunk_sem : ISem 77109 75165 75197) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75197.chunk_sem : ISem 77109 75197 75229) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75229.chunk_sem : ISem 77109 75229 75261) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75261.chunk_sem : ISem 77109 75261 75293) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75293.chunk_sem : ISem 77109 75293 75325) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75325.chunk_sem : ISem 77109 75325 75357) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75357.chunk_sem : ISem 77109 75357 75389) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75389.chunk_sem : ISem 77109 75389 75421) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75421.chunk_sem : ISem 77109 75421 75453) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75453.chunk_sem : ISem 77109 75453 75485) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75485.chunk_sem : ISem 77109 75485 75517) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75517.chunk_sem : ISem 77109 75517 75549) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75549.chunk_sem : ISem 77109 75549 75581) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75581.chunk_sem : ISem 77109 75581 75613) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75613.chunk_sem : ISem 77109 75613 75645) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75645.chunk_sem : ISem 77109 75645 75677) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75677.chunk_sem : ISem 77109 75677 75709) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75709.chunk_sem : ISem 77109 75709 75741) (isem_trans (Zimin.F42.Z3Tree.Checks.B25_75741.chunk_sem : ISem 77109 75741 75773) (Zimin.F42.Z3Tree.Checks.B25_75773.chunk_sem : ISem 77109 75773 75805)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB26_0
