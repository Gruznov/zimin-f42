import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B14_09775
import Zimin.F42.Z3Tree.Checks.B14_09903
import Zimin.F42.Z3Tree.Checks.B14_10031
import Zimin.F42.Z3Tree.Checks.B14_10159

/-!
# Full tree — segment `SegB15_1` (length 15): the checked branches of the parents 9775 … 10262, live children below 15115

The interval of 4 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB15_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 15115 9775 10263 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B14_09775.chunk_sem : ISem 15115 9775 9903) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_09903.chunk_sem : ISem 15115 9903 10031) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_10031.chunk_sem : ISem 15115 10031 10159) (Zimin.F42.Z3Tree.Checks.B14_10159.chunk_sem : ISem 15115 10159 10263)))
end Zimin.F42.Z3Tree.Seg.SegB15_1
