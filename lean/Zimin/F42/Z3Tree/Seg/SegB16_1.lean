import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B15_13463
import Zimin.F42.Z3Tree.Checks.B15_13591
import Zimin.F42.Z3Tree.Checks.B15_13719
import Zimin.F42.Z3Tree.Checks.B15_13847
import Zimin.F42.Z3Tree.Checks.B15_13975
import Zimin.F42.Z3Tree.Checks.B15_14103
import Zimin.F42.Z3Tree.Checks.B15_14231
import Zimin.F42.Z3Tree.Checks.B15_14359
import Zimin.F42.Z3Tree.Checks.B15_14487
import Zimin.F42.Z3Tree.Checks.B15_14615
import Zimin.F42.Z3Tree.Checks.B15_14743
import Zimin.F42.Z3Tree.Checks.B15_14871
import Zimin.F42.Z3Tree.Checks.B15_14999

/-!
# Full tree — segment `SegB16_1` (length 16): the checked branches of the parents 13463 … 15114, live children below 21353

The interval of 13 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB16_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 21353 13463 15115 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B15_13463.chunk_sem : ISem 21353 13463 13591) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_13591.chunk_sem : ISem 21353 13591 13719) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_13719.chunk_sem : ISem 21353 13719 13847) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_13847.chunk_sem : ISem 21353 13847 13975) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_13975.chunk_sem : ISem 21353 13975 14103) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_14103.chunk_sem : ISem 21353 14103 14231) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_14231.chunk_sem : ISem 21353 14231 14359) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_14359.chunk_sem : ISem 21353 14359 14487) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_14487.chunk_sem : ISem 21353 14487 14615) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_14615.chunk_sem : ISem 21353 14615 14743) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_14743.chunk_sem : ISem 21353 14743 14871) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_14871.chunk_sem : ISem 21353 14871 14999) (Zimin.F42.Z3Tree.Checks.B15_14999.chunk_sem : ISem 21353 14999 15115))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB16_1
