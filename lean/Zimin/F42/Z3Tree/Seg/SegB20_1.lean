import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B19_40547
import Zimin.F42.Z3Tree.Checks.B19_40675
import Zimin.F42.Z3Tree.Checks.B19_40803
import Zimin.F42.Z3Tree.Checks.B19_40931
import Zimin.F42.Z3Tree.Checks.B19_41059
import Zimin.F42.Z3Tree.Checks.B19_41187
import Zimin.F42.Z3Tree.Checks.B19_41315
import Zimin.F42.Z3Tree.Checks.B19_41443
import Zimin.F42.Z3Tree.Checks.B19_41571
import Zimin.F42.Z3Tree.Checks.B19_41699
import Zimin.F42.Z3Tree.Checks.B19_41827
import Zimin.F42.Z3Tree.Checks.B19_41955
import Zimin.F42.Z3Tree.Checks.B19_42083
import Zimin.F42.Z3Tree.Checks.B19_42211
import Zimin.F42.Z3Tree.Checks.B19_42339
import Zimin.F42.Z3Tree.Checks.B19_42467
import Zimin.F42.Z3Tree.Checks.B19_42595
import Zimin.F42.Z3Tree.Checks.B19_42723
import Zimin.F42.Z3Tree.Checks.B19_42851
import Zimin.F42.Z3Tree.Checks.B19_42979
import Zimin.F42.Z3Tree.Checks.B19_43107
import Zimin.F42.Z3Tree.Checks.B19_43235
import Zimin.F42.Z3Tree.Checks.B19_43363
import Zimin.F42.Z3Tree.Checks.B19_43491

/-!
# Full tree — segment `SegB20_1` (length 20): the checked branches of the parents 40547 … 43618, live children below 54811

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB20_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 54811 40547 43619 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B19_40547.chunk_sem : ISem 54811 40547 40675) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_40675.chunk_sem : ISem 54811 40675 40803) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_40803.chunk_sem : ISem 54811 40803 40931) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_40931.chunk_sem : ISem 54811 40931 41059) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41059.chunk_sem : ISem 54811 41059 41187) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41187.chunk_sem : ISem 54811 41187 41315) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41315.chunk_sem : ISem 54811 41315 41443) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41443.chunk_sem : ISem 54811 41443 41571) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41571.chunk_sem : ISem 54811 41571 41699) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41699.chunk_sem : ISem 54811 41699 41827) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41827.chunk_sem : ISem 54811 41827 41955) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_41955.chunk_sem : ISem 54811 41955 42083) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42083.chunk_sem : ISem 54811 42083 42211) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42211.chunk_sem : ISem 54811 42211 42339) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42339.chunk_sem : ISem 54811 42339 42467) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42467.chunk_sem : ISem 54811 42467 42595) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42595.chunk_sem : ISem 54811 42595 42723) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42723.chunk_sem : ISem 54811 42723 42851) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42851.chunk_sem : ISem 54811 42851 42979) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_42979.chunk_sem : ISem 54811 42979 43107) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_43107.chunk_sem : ISem 54811 43107 43235) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_43235.chunk_sem : ISem 54811 43235 43363) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_43363.chunk_sem : ISem 54811 43363 43491) (Zimin.F42.Z3Tree.Checks.B19_43491.chunk_sem : ISem 54811 43491 43619)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB20_1
