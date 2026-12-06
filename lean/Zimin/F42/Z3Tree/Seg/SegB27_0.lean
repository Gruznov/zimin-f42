import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B26_76469
import Zimin.F42.Z3Tree.Checks.B26_76501
import Zimin.F42.Z3Tree.Checks.B26_76533
import Zimin.F42.Z3Tree.Checks.B26_76565
import Zimin.F42.Z3Tree.Checks.B26_76597
import Zimin.F42.Z3Tree.Checks.B26_76629
import Zimin.F42.Z3Tree.Checks.B26_76661
import Zimin.F42.Z3Tree.Checks.B26_76693
import Zimin.F42.Z3Tree.Checks.B26_76725
import Zimin.F42.Z3Tree.Checks.B26_76757
import Zimin.F42.Z3Tree.Checks.B26_76789
import Zimin.F42.Z3Tree.Checks.B26_76821
import Zimin.F42.Z3Tree.Checks.B26_76853
import Zimin.F42.Z3Tree.Checks.B26_76885
import Zimin.F42.Z3Tree.Checks.B26_76917
import Zimin.F42.Z3Tree.Checks.B26_76949
import Zimin.F42.Z3Tree.Checks.B26_76981
import Zimin.F42.Z3Tree.Checks.B26_77013
import Zimin.F42.Z3Tree.Checks.B26_77045
import Zimin.F42.Z3Tree.Checks.B26_77077

/-!
# Full tree — segment `SegB27_0` (length 27): the checked branches of the parents 76469 … 77108, live children below 77333

The interval of 20 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB27_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 77333 76469 77109 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B26_76469.chunk_sem : ISem 77333 76469 76501) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76501.chunk_sem : ISem 77333 76501 76533) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76533.chunk_sem : ISem 77333 76533 76565) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76565.chunk_sem : ISem 77333 76565 76597) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76597.chunk_sem : ISem 77333 76597 76629) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76629.chunk_sem : ISem 77333 76629 76661) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76661.chunk_sem : ISem 77333 76661 76693) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76693.chunk_sem : ISem 77333 76693 76725) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76725.chunk_sem : ISem 77333 76725 76757) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76757.chunk_sem : ISem 77333 76757 76789) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76789.chunk_sem : ISem 77333 76789 76821) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76821.chunk_sem : ISem 77333 76821 76853) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76853.chunk_sem : ISem 77333 76853 76885) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76885.chunk_sem : ISem 77333 76885 76917) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76917.chunk_sem : ISem 77333 76917 76949) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76949.chunk_sem : ISem 77333 76949 76981) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_76981.chunk_sem : ISem 77333 76981 77013) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_77013.chunk_sem : ISem 77333 77013 77045) (isem_trans (Zimin.F42.Z3Tree.Checks.B26_77045.chunk_sem : ISem 77333 77045 77077) (Zimin.F42.Z3Tree.Checks.B26_77077.chunk_sem : ISem 77333 77077 77109)))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB27_0
