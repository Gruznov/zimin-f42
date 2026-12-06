import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3FullCover.Checks.Br28R_0
import Zimin.F42.Z3FullCover.Checks.Br28R_1
import Zimin.F42.Z3FullCover.Checks.Br28R_2
import Zimin.F42.Z3FullCover.Checks.Br28R_3
import Zimin.F42.Z3Tree.Checks.B27_77141
import Zimin.F42.Z3Tree.Checks.B27_77157
import Zimin.F42.Z3Tree.Checks.B27_77173
import Zimin.F42.Z3Tree.Checks.B27_77189
import Zimin.F42.Z3Tree.Checks.B27_77205
import Zimin.F42.Z3Tree.Checks.B27_77221
import Zimin.F42.Z3Tree.Checks.B27_77237
import Zimin.F42.Z3Tree.Checks.B27_77253
import Zimin.F42.Z3Tree.Checks.B27_77269
import Zimin.F42.Z3Tree.Checks.B27_77285
import Zimin.F42.Z3Tree.Checks.B27_77301
import Zimin.F42.Z3Tree.Checks.B27_77317

/-!
# Full tree — segment `SegB28_0` (length 28): the checked branches of the parents 77109 … 77332, live children below 77381

The interval of 12 check modules and `Br28R_0`, `Br28R_1`, `Br28R_2`, `Br28R_3`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB28_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 77381 77109 77333 :=
  isem_trans (isem_of_brOkKN 77381 77109 8 Zimin.F42.Z3Full.CoverChecks.Br28R_0.chunk_checked : ISem 77381 77109 77117) (isem_trans (isem_of_brOkKN 77381 77117 8 Zimin.F42.Z3Full.CoverChecks.Br28R_1.chunk_checked : ISem 77381 77117 77125) (isem_trans (isem_of_brOkKN 77381 77125 8 Zimin.F42.Z3Full.CoverChecks.Br28R_2.chunk_checked : ISem 77381 77125 77133) (isem_trans (isem_of_brOkKN 77381 77133 8 Zimin.F42.Z3Full.CoverChecks.Br28R_3.chunk_checked : ISem 77381 77133 77141) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77141.chunk_sem : ISem 77381 77141 77157) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77157.chunk_sem : ISem 77381 77157 77173) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77173.chunk_sem : ISem 77381 77173 77189) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77189.chunk_sem : ISem 77381 77189 77205) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77205.chunk_sem : ISem 77381 77205 77221) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77221.chunk_sem : ISem 77381 77221 77237) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77237.chunk_sem : ISem 77381 77237 77253) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77253.chunk_sem : ISem 77381 77253 77269) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77269.chunk_sem : ISem 77381 77269 77285) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77285.chunk_sem : ISem 77381 77285 77301) (isem_trans (Zimin.F42.Z3Tree.Checks.B27_77301.chunk_sem : ISem 77381 77301 77317) (Zimin.F42.Z3Tree.Checks.B27_77317.chunk_sem : ISem 77381 77317 77333)))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB28_0
