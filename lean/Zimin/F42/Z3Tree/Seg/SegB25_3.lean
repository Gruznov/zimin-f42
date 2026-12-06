import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B24_74695
import Zimin.F42.Z3Tree.Checks.B24_74727
import Zimin.F42.Z3Tree.Checks.B24_74759
import Zimin.F42.Z3Tree.Checks.B24_74791
import Zimin.F42.Z3Tree.Checks.B24_74823
import Zimin.F42.Z3Tree.Checks.B24_74855
import Zimin.F42.Z3Tree.Checks.B24_74887
import Zimin.F42.Z3Tree.Checks.B24_74919
import Zimin.F42.Z3Tree.Checks.B24_74951
import Zimin.F42.Z3Tree.Checks.B24_74983
import Zimin.F42.Z3Tree.Checks.B24_75015

/-!
# Full tree — segment `SegB25_3` (length 25): the checked branches of the parents 74695 … 75036, live children below 76469

The interval of 11 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB25_3
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 76469 74695 75037 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B24_74695.chunk_sem : ISem 76469 74695 74727) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74727.chunk_sem : ISem 76469 74727 74759) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74759.chunk_sem : ISem 76469 74759 74791) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74791.chunk_sem : ISem 76469 74791 74823) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74823.chunk_sem : ISem 76469 74823 74855) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74855.chunk_sem : ISem 76469 74855 74887) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74887.chunk_sem : ISem 76469 74887 74919) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74919.chunk_sem : ISem 76469 74919 74951) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74951.chunk_sem : ISem 76469 74951 74983) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74983.chunk_sem : ISem 76469 74983 75015) (Zimin.F42.Z3Tree.Checks.B24_75015.chunk_sem : ISem 76469 75015 75037))))))))))
end Zimin.F42.Z3Tree.Seg.SegB25_3
