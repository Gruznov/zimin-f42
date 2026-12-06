import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B23_69755
import Zimin.F42.Z3Tree.Checks.B23_69819
import Zimin.F42.Z3Tree.Checks.B23_69883
import Zimin.F42.Z3Tree.Checks.B23_69947
import Zimin.F42.Z3Tree.Checks.B23_70011
import Zimin.F42.Z3Tree.Checks.B23_70075
import Zimin.F42.Z3Tree.Checks.B23_70139
import Zimin.F42.Z3Tree.Checks.B23_70203
import Zimin.F42.Z3Tree.Checks.B23_70267
import Zimin.F42.Z3Tree.Checks.B23_70331
import Zimin.F42.Z3Tree.Checks.B23_70395
import Zimin.F42.Z3Tree.Checks.B23_70459
import Zimin.F42.Z3Tree.Checks.B23_70523
import Zimin.F42.Z3Tree.Checks.B23_70587
import Zimin.F42.Z3Tree.Checks.B23_70651
import Zimin.F42.Z3Tree.Checks.B23_70715
import Zimin.F42.Z3Tree.Checks.B23_70779
import Zimin.F42.Z3Tree.Checks.B23_70843
import Zimin.F42.Z3Tree.Checks.B23_70907
import Zimin.F42.Z3Tree.Checks.B23_70971
import Zimin.F42.Z3Tree.Checks.B23_71035
import Zimin.F42.Z3Tree.Checks.B23_71099
import Zimin.F42.Z3Tree.Checks.B23_71163
import Zimin.F42.Z3Tree.Checks.B23_71227

/-!
# Full tree — segment `SegB24_1` (length 24): the checked branches of the parents 69755 … 71290, live children below 75037

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB24_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 75037 69755 71291 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B23_69755.chunk_sem : ISem 75037 69755 69819) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69819.chunk_sem : ISem 75037 69819 69883) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69883.chunk_sem : ISem 75037 69883 69947) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_69947.chunk_sem : ISem 75037 69947 70011) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70011.chunk_sem : ISem 75037 70011 70075) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70075.chunk_sem : ISem 75037 70075 70139) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70139.chunk_sem : ISem 75037 70139 70203) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70203.chunk_sem : ISem 75037 70203 70267) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70267.chunk_sem : ISem 75037 70267 70331) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70331.chunk_sem : ISem 75037 70331 70395) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70395.chunk_sem : ISem 75037 70395 70459) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70459.chunk_sem : ISem 75037 70459 70523) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70523.chunk_sem : ISem 75037 70523 70587) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70587.chunk_sem : ISem 75037 70587 70651) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70651.chunk_sem : ISem 75037 70651 70715) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70715.chunk_sem : ISem 75037 70715 70779) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70779.chunk_sem : ISem 75037 70779 70843) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70843.chunk_sem : ISem 75037 70843 70907) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70907.chunk_sem : ISem 75037 70907 70971) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_70971.chunk_sem : ISem 75037 70971 71035) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71035.chunk_sem : ISem 75037 71035 71099) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71099.chunk_sem : ISem 75037 71099 71163) (isem_trans (Zimin.F42.Z3Tree.Checks.B23_71163.chunk_sem : ISem 75037 71163 71227) (Zimin.F42.Z3Tree.Checks.B23_71227.chunk_sem : ISem 75037 71227 71291)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB24_1
