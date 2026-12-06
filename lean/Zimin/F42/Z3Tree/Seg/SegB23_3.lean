import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B22_66883
import Zimin.F42.Z3Tree.Checks.B22_66947
import Zimin.F42.Z3Tree.Checks.B22_67011
import Zimin.F42.Z3Tree.Checks.B22_67075
import Zimin.F42.Z3Tree.Checks.B22_67139
import Zimin.F42.Z3Tree.Checks.B22_67203
import Zimin.F42.Z3Tree.Checks.B22_67267
import Zimin.F42.Z3Tree.Checks.B22_67331
import Zimin.F42.Z3Tree.Checks.B22_67395
import Zimin.F42.Z3Tree.Checks.B22_67459
import Zimin.F42.Z3Tree.Checks.B22_67523
import Zimin.F42.Z3Tree.Checks.B22_67587
import Zimin.F42.Z3Tree.Checks.B22_67651
import Zimin.F42.Z3Tree.Checks.B22_67715
import Zimin.F42.Z3Tree.Checks.B22_67779
import Zimin.F42.Z3Tree.Checks.B22_67843
import Zimin.F42.Z3Tree.Checks.B22_67907
import Zimin.F42.Z3Tree.Checks.B22_67971
import Zimin.F42.Z3Tree.Checks.B22_68035
import Zimin.F42.Z3Tree.Checks.B22_68099
import Zimin.F42.Z3Tree.Checks.B22_68163

/-!
# Full tree — segment `SegB23_3` (length 23): the checked branches of the parents 66883 … 68186, live children below 72391

The interval of 21 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB23_3
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 72391 66883 68187 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B22_66883.chunk_sem : ISem 72391 66883 66947) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_66947.chunk_sem : ISem 72391 66947 67011) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67011.chunk_sem : ISem 72391 67011 67075) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67075.chunk_sem : ISem 72391 67075 67139) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67139.chunk_sem : ISem 72391 67139 67203) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67203.chunk_sem : ISem 72391 67203 67267) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67267.chunk_sem : ISem 72391 67267 67331) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67331.chunk_sem : ISem 72391 67331 67395) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67395.chunk_sem : ISem 72391 67395 67459) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67459.chunk_sem : ISem 72391 67459 67523) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67523.chunk_sem : ISem 72391 67523 67587) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67587.chunk_sem : ISem 72391 67587 67651) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67651.chunk_sem : ISem 72391 67651 67715) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67715.chunk_sem : ISem 72391 67715 67779) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67779.chunk_sem : ISem 72391 67779 67843) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67843.chunk_sem : ISem 72391 67843 67907) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67907.chunk_sem : ISem 72391 67907 67971) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_67971.chunk_sem : ISem 72391 67971 68035) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_68035.chunk_sem : ISem 72391 68035 68099) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_68099.chunk_sem : ISem 72391 68099 68163) (Zimin.F42.Z3Tree.Checks.B22_68163.chunk_sem : ISem 72391 68163 68187))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB23_3
