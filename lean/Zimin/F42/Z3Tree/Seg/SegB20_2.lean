import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B19_43619
import Zimin.F42.Z3Tree.Checks.B19_43747
import Zimin.F42.Z3Tree.Checks.B19_43875
import Zimin.F42.Z3Tree.Checks.B19_44003
import Zimin.F42.Z3Tree.Checks.B19_44131
import Zimin.F42.Z3Tree.Checks.B19_44259
import Zimin.F42.Z3Tree.Checks.B19_44387
import Zimin.F42.Z3Tree.Checks.B19_44515
import Zimin.F42.Z3Tree.Checks.B19_44643
import Zimin.F42.Z3Tree.Checks.B19_44771
import Zimin.F42.Z3Tree.Checks.B19_44899
import Zimin.F42.Z3Tree.Checks.B19_45027
import Zimin.F42.Z3Tree.Checks.B19_45155
import Zimin.F42.Z3Tree.Checks.B19_45283
import Zimin.F42.Z3Tree.Checks.B19_45411
import Zimin.F42.Z3Tree.Checks.B19_45539
import Zimin.F42.Z3Tree.Checks.B19_45667
import Zimin.F42.Z3Tree.Checks.B19_45795
import Zimin.F42.Z3Tree.Checks.B19_45923
import Zimin.F42.Z3Tree.Checks.B19_46051
import Zimin.F42.Z3Tree.Checks.B19_46179

/-!
# Full tree — segment `SegB20_2` (length 20): the checked branches of the parents 43619 … 46290, live children below 54811

The interval of 21 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB20_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 54811 43619 46291 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B19_43619.chunk_sem : ISem 54811 43619 43747) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_43747.chunk_sem : ISem 54811 43747 43875) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_43875.chunk_sem : ISem 54811 43875 44003) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44003.chunk_sem : ISem 54811 44003 44131) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44131.chunk_sem : ISem 54811 44131 44259) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44259.chunk_sem : ISem 54811 44259 44387) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44387.chunk_sem : ISem 54811 44387 44515) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44515.chunk_sem : ISem 54811 44515 44643) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44643.chunk_sem : ISem 54811 44643 44771) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44771.chunk_sem : ISem 54811 44771 44899) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_44899.chunk_sem : ISem 54811 44899 45027) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45027.chunk_sem : ISem 54811 45027 45155) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45155.chunk_sem : ISem 54811 45155 45283) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45283.chunk_sem : ISem 54811 45283 45411) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45411.chunk_sem : ISem 54811 45411 45539) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45539.chunk_sem : ISem 54811 45539 45667) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45667.chunk_sem : ISem 54811 45667 45795) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45795.chunk_sem : ISem 54811 45795 45923) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_45923.chunk_sem : ISem 54811 45923 46051) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_46051.chunk_sem : ISem 54811 46051 46179) (Zimin.F42.Z3Tree.Checks.B19_46179.chunk_sem : ISem 54811 46179 46291))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB20_2
