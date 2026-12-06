import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B20_47827
import Zimin.F42.Z3Tree.Checks.B20_47891
import Zimin.F42.Z3Tree.Checks.B20_47955
import Zimin.F42.Z3Tree.Checks.B20_48019
import Zimin.F42.Z3Tree.Checks.B20_48083
import Zimin.F42.Z3Tree.Checks.B20_48147
import Zimin.F42.Z3Tree.Checks.B20_48211
import Zimin.F42.Z3Tree.Checks.B20_48275
import Zimin.F42.Z3Tree.Checks.B20_48339
import Zimin.F42.Z3Tree.Checks.B20_48403
import Zimin.F42.Z3Tree.Checks.B20_48467
import Zimin.F42.Z3Tree.Checks.B20_48531
import Zimin.F42.Z3Tree.Checks.B20_48595
import Zimin.F42.Z3Tree.Checks.B20_48659
import Zimin.F42.Z3Tree.Checks.B20_48723
import Zimin.F42.Z3Tree.Checks.B20_48787
import Zimin.F42.Z3Tree.Checks.B20_48851
import Zimin.F42.Z3Tree.Checks.B20_48915
import Zimin.F42.Z3Tree.Checks.B20_48979
import Zimin.F42.Z3Tree.Checks.B20_49043
import Zimin.F42.Z3Tree.Checks.B20_49107
import Zimin.F42.Z3Tree.Checks.B20_49171
import Zimin.F42.Z3Tree.Checks.B20_49235
import Zimin.F42.Z3Tree.Checks.B20_49299

/-!
# Full tree — segment `SegB21_1` (length 21): the checked branches of the parents 47827 … 49362, live children below 62275

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB21_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 62275 47827 49363 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B20_47827.chunk_sem : ISem 62275 47827 47891) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47891.chunk_sem : ISem 62275 47891 47955) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47955.chunk_sem : ISem 62275 47955 48019) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48019.chunk_sem : ISem 62275 48019 48083) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48083.chunk_sem : ISem 62275 48083 48147) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48147.chunk_sem : ISem 62275 48147 48211) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48211.chunk_sem : ISem 62275 48211 48275) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48275.chunk_sem : ISem 62275 48275 48339) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48339.chunk_sem : ISem 62275 48339 48403) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48403.chunk_sem : ISem 62275 48403 48467) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48467.chunk_sem : ISem 62275 48467 48531) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48531.chunk_sem : ISem 62275 48531 48595) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48595.chunk_sem : ISem 62275 48595 48659) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48659.chunk_sem : ISem 62275 48659 48723) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48723.chunk_sem : ISem 62275 48723 48787) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48787.chunk_sem : ISem 62275 48787 48851) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48851.chunk_sem : ISem 62275 48851 48915) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48915.chunk_sem : ISem 62275 48915 48979) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_48979.chunk_sem : ISem 62275 48979 49043) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49043.chunk_sem : ISem 62275 49043 49107) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49107.chunk_sem : ISem 62275 49107 49171) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49171.chunk_sem : ISem 62275 49171 49235) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49235.chunk_sem : ISem 62275 49235 49299) (Zimin.F42.Z3Tree.Checks.B20_49299.chunk_sem : ISem 62275 49299 49363)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB21_1
