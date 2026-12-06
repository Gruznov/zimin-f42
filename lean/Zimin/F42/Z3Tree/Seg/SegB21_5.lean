import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B20_53971
import Zimin.F42.Z3Tree.Checks.B20_54035
import Zimin.F42.Z3Tree.Checks.B20_54099
import Zimin.F42.Z3Tree.Checks.B20_54163
import Zimin.F42.Z3Tree.Checks.B20_54227
import Zimin.F42.Z3Tree.Checks.B20_54291
import Zimin.F42.Z3Tree.Checks.B20_54355
import Zimin.F42.Z3Tree.Checks.B20_54419
import Zimin.F42.Z3Tree.Checks.B20_54483
import Zimin.F42.Z3Tree.Checks.B20_54547
import Zimin.F42.Z3Tree.Checks.B20_54611
import Zimin.F42.Z3Tree.Checks.B20_54675
import Zimin.F42.Z3Tree.Checks.B20_54739
import Zimin.F42.Z3Tree.Checks.B20_54803

/-!
# Full tree — segment `SegB21_5` (length 21): the checked branches of the parents 53971 … 54810, live children below 62275

The interval of 14 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB21_5
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 62275 53971 54811 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B20_53971.chunk_sem : ISem 62275 53971 54035) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54035.chunk_sem : ISem 62275 54035 54099) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54099.chunk_sem : ISem 62275 54099 54163) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54163.chunk_sem : ISem 62275 54163 54227) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54227.chunk_sem : ISem 62275 54227 54291) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54291.chunk_sem : ISem 62275 54291 54355) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54355.chunk_sem : ISem 62275 54355 54419) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54419.chunk_sem : ISem 62275 54419 54483) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54483.chunk_sem : ISem 62275 54483 54547) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54547.chunk_sem : ISem 62275 54547 54611) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54611.chunk_sem : ISem 62275 54611 54675) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54675.chunk_sem : ISem 62275 54675 54739) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_54739.chunk_sem : ISem 62275 54739 54803) (Zimin.F42.Z3Tree.Checks.B20_54803.chunk_sem : ISem 62275 54803 54811)))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB21_5
