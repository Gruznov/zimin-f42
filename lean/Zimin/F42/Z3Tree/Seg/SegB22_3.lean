import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B21_59419
import Zimin.F42.Z3Tree.Checks.B21_59483
import Zimin.F42.Z3Tree.Checks.B21_59547
import Zimin.F42.Z3Tree.Checks.B21_59611
import Zimin.F42.Z3Tree.Checks.B21_59675
import Zimin.F42.Z3Tree.Checks.B21_59739
import Zimin.F42.Z3Tree.Checks.B21_59803
import Zimin.F42.Z3Tree.Checks.B21_59867
import Zimin.F42.Z3Tree.Checks.B21_59931
import Zimin.F42.Z3Tree.Checks.B21_59995
import Zimin.F42.Z3Tree.Checks.B21_60059
import Zimin.F42.Z3Tree.Checks.B21_60123
import Zimin.F42.Z3Tree.Checks.B21_60187
import Zimin.F42.Z3Tree.Checks.B21_60251
import Zimin.F42.Z3Tree.Checks.B21_60315
import Zimin.F42.Z3Tree.Checks.B21_60379
import Zimin.F42.Z3Tree.Checks.B21_60443
import Zimin.F42.Z3Tree.Checks.B21_60507
import Zimin.F42.Z3Tree.Checks.B21_60571
import Zimin.F42.Z3Tree.Checks.B21_60635
import Zimin.F42.Z3Tree.Checks.B21_60699
import Zimin.F42.Z3Tree.Checks.B21_60763
import Zimin.F42.Z3Tree.Checks.B21_60827
import Zimin.F42.Z3Tree.Checks.B21_60891

/-!
# Full tree — segment `SegB22_3` (length 22): the checked branches of the parents 59419 … 60954, live children below 68187

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB22_3
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 68187 59419 60955 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B21_59419.chunk_sem : ISem 68187 59419 59483) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59483.chunk_sem : ISem 68187 59483 59547) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59547.chunk_sem : ISem 68187 59547 59611) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59611.chunk_sem : ISem 68187 59611 59675) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59675.chunk_sem : ISem 68187 59675 59739) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59739.chunk_sem : ISem 68187 59739 59803) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59803.chunk_sem : ISem 68187 59803 59867) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59867.chunk_sem : ISem 68187 59867 59931) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59931.chunk_sem : ISem 68187 59931 59995) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_59995.chunk_sem : ISem 68187 59995 60059) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60059.chunk_sem : ISem 68187 60059 60123) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60123.chunk_sem : ISem 68187 60123 60187) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60187.chunk_sem : ISem 68187 60187 60251) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60251.chunk_sem : ISem 68187 60251 60315) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60315.chunk_sem : ISem 68187 60315 60379) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60379.chunk_sem : ISem 68187 60379 60443) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60443.chunk_sem : ISem 68187 60443 60507) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60507.chunk_sem : ISem 68187 60507 60571) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60571.chunk_sem : ISem 68187 60571 60635) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60635.chunk_sem : ISem 68187 60635 60699) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60699.chunk_sem : ISem 68187 60699 60763) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60763.chunk_sem : ISem 68187 60763 60827) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_60827.chunk_sem : ISem 68187 60827 60891) (Zimin.F42.Z3Tree.Checks.B21_60891.chunk_sem : ISem 68187 60891 60955)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB22_3
