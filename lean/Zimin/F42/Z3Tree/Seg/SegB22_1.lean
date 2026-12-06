import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B21_56347
import Zimin.F42.Z3Tree.Checks.B21_56411
import Zimin.F42.Z3Tree.Checks.B21_56475
import Zimin.F42.Z3Tree.Checks.B21_56539
import Zimin.F42.Z3Tree.Checks.B21_56603
import Zimin.F42.Z3Tree.Checks.B21_56667
import Zimin.F42.Z3Tree.Checks.B21_56731
import Zimin.F42.Z3Tree.Checks.B21_56795
import Zimin.F42.Z3Tree.Checks.B21_56859
import Zimin.F42.Z3Tree.Checks.B21_56923
import Zimin.F42.Z3Tree.Checks.B21_56987
import Zimin.F42.Z3Tree.Checks.B21_57051
import Zimin.F42.Z3Tree.Checks.B21_57115
import Zimin.F42.Z3Tree.Checks.B21_57179
import Zimin.F42.Z3Tree.Checks.B21_57243
import Zimin.F42.Z3Tree.Checks.B21_57307
import Zimin.F42.Z3Tree.Checks.B21_57371
import Zimin.F42.Z3Tree.Checks.B21_57435
import Zimin.F42.Z3Tree.Checks.B21_57499
import Zimin.F42.Z3Tree.Checks.B21_57563
import Zimin.F42.Z3Tree.Checks.B21_57627
import Zimin.F42.Z3Tree.Checks.B21_57691
import Zimin.F42.Z3Tree.Checks.B21_57755
import Zimin.F42.Z3Tree.Checks.B21_57819

/-!
# Full tree — segment `SegB22_1` (length 22): the checked branches of the parents 56347 … 57882, live children below 68187

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB22_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 68187 56347 57883 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B21_56347.chunk_sem : ISem 68187 56347 56411) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56411.chunk_sem : ISem 68187 56411 56475) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56475.chunk_sem : ISem 68187 56475 56539) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56539.chunk_sem : ISem 68187 56539 56603) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56603.chunk_sem : ISem 68187 56603 56667) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56667.chunk_sem : ISem 68187 56667 56731) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56731.chunk_sem : ISem 68187 56731 56795) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56795.chunk_sem : ISem 68187 56795 56859) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56859.chunk_sem : ISem 68187 56859 56923) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56923.chunk_sem : ISem 68187 56923 56987) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_56987.chunk_sem : ISem 68187 56987 57051) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57051.chunk_sem : ISem 68187 57051 57115) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57115.chunk_sem : ISem 68187 57115 57179) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57179.chunk_sem : ISem 68187 57179 57243) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57243.chunk_sem : ISem 68187 57243 57307) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57307.chunk_sem : ISem 68187 57307 57371) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57371.chunk_sem : ISem 68187 57371 57435) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57435.chunk_sem : ISem 68187 57435 57499) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57499.chunk_sem : ISem 68187 57499 57563) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57563.chunk_sem : ISem 68187 57563 57627) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57627.chunk_sem : ISem 68187 57627 57691) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57691.chunk_sem : ISem 68187 57691 57755) (isem_trans (Zimin.F42.Z3Tree.Checks.B21_57755.chunk_sem : ISem 68187 57755 57819) (Zimin.F42.Z3Tree.Checks.B21_57819.chunk_sem : ISem 68187 57819 57883)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB22_1
