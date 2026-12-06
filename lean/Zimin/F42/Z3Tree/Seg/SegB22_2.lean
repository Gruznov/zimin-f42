import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B21_57883
import Zimin.F42.Z3Tree.Checks.B21_57947
import Zimin.F42.Z3Tree.Checks.B21_58011
import Zimin.F42.Z3Tree.Checks.B21_58075
import Zimin.F42.Z3Tree.Checks.B21_58139
import Zimin.F42.Z3Tree.Checks.B21_58203
import Zimin.F42.Z3Tree.Checks.B21_58267
import Zimin.F42.Z3Tree.Checks.B21_58331
import Zimin.F42.Z3Tree.Checks.B21_58395
import Zimin.F42.Z3Tree.Checks.B21_58459
import Zimin.F42.Z3Tree.Checks.B21_58523
import Zimin.F42.Z3Tree.Checks.B21_58587
import Zimin.F42.Z3Tree.Checks.B21_58651
import Zimin.F42.Z3Tree.Checks.B21_58715
import Zimin.F42.Z3Tree.Checks.B21_58779
import Zimin.F42.Z3Tree.Checks.B21_58843
import Zimin.F42.Z3Tree.Checks.B21_58907
import Zimin.F42.Z3Tree.Checks.B21_58971
import Zimin.F42.Z3Tree.Checks.B21_59035
import Zimin.F42.Z3Tree.Checks.B21_59099
import Zimin.F42.Z3Tree.Checks.B21_59163
import Zimin.F42.Z3Tree.Checks.B21_59227
import Zimin.F42.Z3Tree.Checks.B21_59291
import Zimin.F42.Z3Tree.Checks.B21_59355

/-!
# Full tree — segment `SegB22_2` (length 22): the checked branches of the parents 57883 … 59418, live children below 68187

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB22_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 68187 57883 59419 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B21_57883.chunk_sem : ISem 68187 57883 57947) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57947.chunk_sem : ISem 68187 57947 58011) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58011.chunk_sem : ISem 68187 58011 58075) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58075.chunk_sem : ISem 68187 58075 58139) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58139.chunk_sem : ISem 68187 58139 58203) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58203.chunk_sem : ISem 68187 58203 58267) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58267.chunk_sem : ISem 68187 58267 58331) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58331.chunk_sem : ISem 68187 58331 58395) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58395.chunk_sem : ISem 68187 58395 58459) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58459.chunk_sem : ISem 68187 58459 58523) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58523.chunk_sem : ISem 68187 58523 58587) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58587.chunk_sem : ISem 68187 58587 58651) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58651.chunk_sem : ISem 68187 58651 58715) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58715.chunk_sem : ISem 68187 58715 58779) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58779.chunk_sem : ISem 68187 58779 58843) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58843.chunk_sem : ISem 68187 58843 58907) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58907.chunk_sem : ISem 68187 58907 58971) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_58971.chunk_sem : ISem 68187 58971 59035) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59035.chunk_sem : ISem 68187 59035 59099) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59099.chunk_sem : ISem 68187 59099 59163) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59163.chunk_sem : ISem 68187 59163 59227) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59227.chunk_sem : ISem 68187 59227 59291) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59291.chunk_sem : ISem 68187 59291 59355) (Zimin.F42.Z3Tree.Checks.B21_59355.chunk_sem : ISem 68187 59355 59419)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB22_2
