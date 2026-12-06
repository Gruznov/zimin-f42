import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B17_21353
import Zimin.F42.Z3Tree.Checks.B17_21481
import Zimin.F42.Z3Tree.Checks.B17_21609
import Zimin.F42.Z3Tree.Checks.B17_21737
import Zimin.F42.Z3Tree.Checks.B17_21865
import Zimin.F42.Z3Tree.Checks.B17_21993
import Zimin.F42.Z3Tree.Checks.B17_22121
import Zimin.F42.Z3Tree.Checks.B17_22249
import Zimin.F42.Z3Tree.Checks.B17_22377
import Zimin.F42.Z3Tree.Checks.B17_22505
import Zimin.F42.Z3Tree.Checks.B17_22633
import Zimin.F42.Z3Tree.Checks.B17_22761
import Zimin.F42.Z3Tree.Checks.B17_22889
import Zimin.F42.Z3Tree.Checks.B17_23017
import Zimin.F42.Z3Tree.Checks.B17_23145
import Zimin.F42.Z3Tree.Checks.B17_23273
import Zimin.F42.Z3Tree.Checks.B17_23401
import Zimin.F42.Z3Tree.Checks.B17_23529
import Zimin.F42.Z3Tree.Checks.B17_23657
import Zimin.F42.Z3Tree.Checks.B17_23785
import Zimin.F42.Z3Tree.Checks.B17_23913
import Zimin.F42.Z3Tree.Checks.B17_24041
import Zimin.F42.Z3Tree.Checks.B17_24169
import Zimin.F42.Z3Tree.Checks.B17_24297

/-!
# Full tree — segment `SegB18_0` (length 18): the checked branches of the parents 21353 … 24424, live children below 37411

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB18_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 37411 21353 24425 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B17_21353.chunk_sem : ISem 37411 21353 21481) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_21481.chunk_sem : ISem 37411 21481 21609) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_21609.chunk_sem : ISem 37411 21609 21737) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_21737.chunk_sem : ISem 37411 21737 21865) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_21865.chunk_sem : ISem 37411 21865 21993) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_21993.chunk_sem : ISem 37411 21993 22121) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_22121.chunk_sem : ISem 37411 22121 22249) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_22249.chunk_sem : ISem 37411 22249 22377) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_22377.chunk_sem : ISem 37411 22377 22505) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_22505.chunk_sem : ISem 37411 22505 22633) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_22633.chunk_sem : ISem 37411 22633 22761) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_22761.chunk_sem : ISem 37411 22761 22889) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_22889.chunk_sem : ISem 37411 22889 23017) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23017.chunk_sem : ISem 37411 23017 23145) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23145.chunk_sem : ISem 37411 23145 23273) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23273.chunk_sem : ISem 37411 23273 23401) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23401.chunk_sem : ISem 37411 23401 23529) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23529.chunk_sem : ISem 37411 23529 23657) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23657.chunk_sem : ISem 37411 23657 23785) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23785.chunk_sem : ISem 37411 23785 23913) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_23913.chunk_sem : ISem 37411 23913 24041) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_24041.chunk_sem : ISem 37411 24041 24169) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_24169.chunk_sem : ISem 37411 24169 24297) (Zimin.F42.Z3Tree.Checks.B17_24297.chunk_sem : ISem 37411 24297 24425)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB18_0
