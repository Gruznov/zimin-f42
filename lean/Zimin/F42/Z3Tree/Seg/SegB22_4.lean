import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B21_60955
import Zimin.F42.Z3Tree.Checks.B21_61019
import Zimin.F42.Z3Tree.Checks.B21_61083
import Zimin.F42.Z3Tree.Checks.B21_61147
import Zimin.F42.Z3Tree.Checks.B21_61211
import Zimin.F42.Z3Tree.Checks.B21_61275
import Zimin.F42.Z3Tree.Checks.B21_61339
import Zimin.F42.Z3Tree.Checks.B21_61403
import Zimin.F42.Z3Tree.Checks.B21_61467
import Zimin.F42.Z3Tree.Checks.B21_61531
import Zimin.F42.Z3Tree.Checks.B21_61595
import Zimin.F42.Z3Tree.Checks.B21_61659
import Zimin.F42.Z3Tree.Checks.B21_61723
import Zimin.F42.Z3Tree.Checks.B21_61787
import Zimin.F42.Z3Tree.Checks.B21_61851
import Zimin.F42.Z3Tree.Checks.B21_61915
import Zimin.F42.Z3Tree.Checks.B21_61979
import Zimin.F42.Z3Tree.Checks.B21_62043
import Zimin.F42.Z3Tree.Checks.B21_62107
import Zimin.F42.Z3Tree.Checks.B21_62171
import Zimin.F42.Z3Tree.Checks.B21_62235

/-!
# Full tree — segment `SegB22_4` (length 22): the checked branches of the parents 60955 … 62274, live children below 68187

The interval of 21 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB22_4
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 68187 60955 62275 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B21_60955.chunk_sem : ISem 68187 60955 61019) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61019.chunk_sem : ISem 68187 61019 61083) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61083.chunk_sem : ISem 68187 61083 61147) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61147.chunk_sem : ISem 68187 61147 61211) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61211.chunk_sem : ISem 68187 61211 61275) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61275.chunk_sem : ISem 68187 61275 61339) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61339.chunk_sem : ISem 68187 61339 61403) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61403.chunk_sem : ISem 68187 61403 61467) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61467.chunk_sem : ISem 68187 61467 61531) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61531.chunk_sem : ISem 68187 61531 61595) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61595.chunk_sem : ISem 68187 61595 61659) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61659.chunk_sem : ISem 68187 61659 61723) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61723.chunk_sem : ISem 68187 61723 61787) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61787.chunk_sem : ISem 68187 61787 61851) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61851.chunk_sem : ISem 68187 61851 61915) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61915.chunk_sem : ISem 68187 61915 61979) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_61979.chunk_sem : ISem 68187 61979 62043) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_62043.chunk_sem : ISem 68187 62043 62107) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_62107.chunk_sem : ISem 68187 62107 62171) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_62171.chunk_sem : ISem 68187 62171 62235) (Zimin.F42.Z3Tree.Checks.B21_62235.chunk_sem : ISem 68187 62235 62275))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB22_4
