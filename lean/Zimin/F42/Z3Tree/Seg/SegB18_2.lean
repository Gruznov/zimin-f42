import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B17_27497
import Zimin.F42.Z3Tree.Checks.B17_27625
import Zimin.F42.Z3Tree.Checks.B17_27753
import Zimin.F42.Z3Tree.Checks.B17_27881
import Zimin.F42.Z3Tree.Checks.B17_28009
import Zimin.F42.Z3Tree.Checks.B17_28137
import Zimin.F42.Z3Tree.Checks.B17_28265
import Zimin.F42.Z3Tree.Checks.B17_28393
import Zimin.F42.Z3Tree.Checks.B17_28521
import Zimin.F42.Z3Tree.Checks.B17_28649
import Zimin.F42.Z3Tree.Checks.B17_28777

/-!
# Full tree — segment `SegB18_2` (length 18): the checked branches of the parents 27497 … 28896, live children below 37411

The interval of 11 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB18_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 37411 27497 28897 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B17_27497.chunk_sem : ISem 37411 27497 27625) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_27625.chunk_sem : ISem 37411 27625 27753) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_27753.chunk_sem : ISem 37411 27753 27881) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_27881.chunk_sem : ISem 37411 27881 28009) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_28009.chunk_sem : ISem 37411 28009 28137) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_28137.chunk_sem : ISem 37411 28137 28265) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_28265.chunk_sem : ISem 37411 28265 28393) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_28393.chunk_sem : ISem 37411 28393 28521) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_28521.chunk_sem : ISem 37411 28521 28649) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_28649.chunk_sem : ISem 37411 28649 28777) (Zimin.F42.Z3Tree.Checks.B17_28777.chunk_sem : ISem 37411 28777 28897))))))))))
end Zimin.F42.Z3Tree.Seg.SegB18_2
