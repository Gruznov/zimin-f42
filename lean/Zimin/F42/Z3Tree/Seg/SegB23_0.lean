import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B22_62275
import Zimin.F42.Z3Tree.Checks.B22_62339
import Zimin.F42.Z3Tree.Checks.B22_62403
import Zimin.F42.Z3Tree.Checks.B22_62467
import Zimin.F42.Z3Tree.Checks.B22_62531
import Zimin.F42.Z3Tree.Checks.B22_62595
import Zimin.F42.Z3Tree.Checks.B22_62659
import Zimin.F42.Z3Tree.Checks.B22_62723
import Zimin.F42.Z3Tree.Checks.B22_62787
import Zimin.F42.Z3Tree.Checks.B22_62851
import Zimin.F42.Z3Tree.Checks.B22_62915
import Zimin.F42.Z3Tree.Checks.B22_62979
import Zimin.F42.Z3Tree.Checks.B22_63043
import Zimin.F42.Z3Tree.Checks.B22_63107
import Zimin.F42.Z3Tree.Checks.B22_63171
import Zimin.F42.Z3Tree.Checks.B22_63235
import Zimin.F42.Z3Tree.Checks.B22_63299
import Zimin.F42.Z3Tree.Checks.B22_63363
import Zimin.F42.Z3Tree.Checks.B22_63427
import Zimin.F42.Z3Tree.Checks.B22_63491
import Zimin.F42.Z3Tree.Checks.B22_63555
import Zimin.F42.Z3Tree.Checks.B22_63619
import Zimin.F42.Z3Tree.Checks.B22_63683
import Zimin.F42.Z3Tree.Checks.B22_63747

/-!
# Full tree — segment `SegB23_0` (length 23): the checked branches of the parents 62275 … 63810, live children below 72391

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB23_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 72391 62275 63811 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B22_62275.chunk_sem : ISem 72391 62275 62339) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62339.chunk_sem : ISem 72391 62339 62403) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62403.chunk_sem : ISem 72391 62403 62467) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62467.chunk_sem : ISem 72391 62467 62531) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62531.chunk_sem : ISem 72391 62531 62595) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62595.chunk_sem : ISem 72391 62595 62659) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62659.chunk_sem : ISem 72391 62659 62723) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62723.chunk_sem : ISem 72391 62723 62787) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62787.chunk_sem : ISem 72391 62787 62851) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62851.chunk_sem : ISem 72391 62851 62915) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62915.chunk_sem : ISem 72391 62915 62979) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_62979.chunk_sem : ISem 72391 62979 63043) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63043.chunk_sem : ISem 72391 63043 63107) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63107.chunk_sem : ISem 72391 63107 63171) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63171.chunk_sem : ISem 72391 63171 63235) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63235.chunk_sem : ISem 72391 63235 63299) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63299.chunk_sem : ISem 72391 63299 63363) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63363.chunk_sem : ISem 72391 63363 63427) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63427.chunk_sem : ISem 72391 63427 63491) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63491.chunk_sem : ISem 72391 63491 63555) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63555.chunk_sem : ISem 72391 63555 63619) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63619.chunk_sem : ISem 72391 63619 63683) (isem_trans (Zimin.F42.Z3Tree.Checks.B22_63683.chunk_sem : ISem 72391 63683 63747) (Zimin.F42.Z3Tree.Checks.B22_63747.chunk_sem : ISem 72391 63747 63811)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB23_0
