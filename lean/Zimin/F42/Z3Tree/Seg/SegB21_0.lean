import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B20_46291
import Zimin.F42.Z3Tree.Checks.B20_46355
import Zimin.F42.Z3Tree.Checks.B20_46419
import Zimin.F42.Z3Tree.Checks.B20_46483
import Zimin.F42.Z3Tree.Checks.B20_46547
import Zimin.F42.Z3Tree.Checks.B20_46611
import Zimin.F42.Z3Tree.Checks.B20_46675
import Zimin.F42.Z3Tree.Checks.B20_46739
import Zimin.F42.Z3Tree.Checks.B20_46803
import Zimin.F42.Z3Tree.Checks.B20_46867
import Zimin.F42.Z3Tree.Checks.B20_46931
import Zimin.F42.Z3Tree.Checks.B20_46995
import Zimin.F42.Z3Tree.Checks.B20_47059
import Zimin.F42.Z3Tree.Checks.B20_47123
import Zimin.F42.Z3Tree.Checks.B20_47187
import Zimin.F42.Z3Tree.Checks.B20_47251
import Zimin.F42.Z3Tree.Checks.B20_47315
import Zimin.F42.Z3Tree.Checks.B20_47379
import Zimin.F42.Z3Tree.Checks.B20_47443
import Zimin.F42.Z3Tree.Checks.B20_47507
import Zimin.F42.Z3Tree.Checks.B20_47571
import Zimin.F42.Z3Tree.Checks.B20_47635
import Zimin.F42.Z3Tree.Checks.B20_47699
import Zimin.F42.Z3Tree.Checks.B20_47763

/-!
# Full tree — segment `SegB21_0` (length 21): the checked branches of the parents 46291 … 47826, live children below 62275

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB21_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 62275 46291 47827 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B20_46291.chunk_sem : ISem 62275 46291 46355) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46355.chunk_sem : ISem 62275 46355 46419) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46419.chunk_sem : ISem 62275 46419 46483) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46483.chunk_sem : ISem 62275 46483 46547) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46547.chunk_sem : ISem 62275 46547 46611) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46611.chunk_sem : ISem 62275 46611 46675) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46675.chunk_sem : ISem 62275 46675 46739) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46739.chunk_sem : ISem 62275 46739 46803) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46803.chunk_sem : ISem 62275 46803 46867) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46867.chunk_sem : ISem 62275 46867 46931) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46931.chunk_sem : ISem 62275 46931 46995) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_46995.chunk_sem : ISem 62275 46995 47059) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47059.chunk_sem : ISem 62275 47059 47123) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47123.chunk_sem : ISem 62275 47123 47187) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47187.chunk_sem : ISem 62275 47187 47251) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47251.chunk_sem : ISem 62275 47251 47315) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47315.chunk_sem : ISem 62275 47315 47379) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47379.chunk_sem : ISem 62275 47379 47443) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47443.chunk_sem : ISem 62275 47443 47507) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47507.chunk_sem : ISem 62275 47507 47571) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47571.chunk_sem : ISem 62275 47571 47635) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47635.chunk_sem : ISem 62275 47635 47699) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_47699.chunk_sem : ISem 62275 47699 47763) (Zimin.F42.Z3Tree.Checks.B20_47763.chunk_sem : ISem 62275 47763 47827)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB21_0
