import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Branch20
import Zimin.F42.Z3Tree.Checks.B19_37475
import Zimin.F42.Z3Tree.Checks.B19_37603
import Zimin.F42.Z3Tree.Checks.B19_37731
import Zimin.F42.Z3Tree.Checks.B19_37859
import Zimin.F42.Z3Tree.Checks.B19_37987
import Zimin.F42.Z3Tree.Checks.B19_38115
import Zimin.F42.Z3Tree.Checks.B19_38243
import Zimin.F42.Z3Tree.Checks.B19_38371
import Zimin.F42.Z3Tree.Checks.B19_38499
import Zimin.F42.Z3Tree.Checks.B19_38627
import Zimin.F42.Z3Tree.Checks.B19_38755
import Zimin.F42.Z3Tree.Checks.B19_38883
import Zimin.F42.Z3Tree.Checks.B19_39011
import Zimin.F42.Z3Tree.Checks.B19_39139
import Zimin.F42.Z3Tree.Checks.B19_39267
import Zimin.F42.Z3Tree.Checks.B19_39395
import Zimin.F42.Z3Tree.Checks.B19_39523
import Zimin.F42.Z3Tree.Checks.B19_39651
import Zimin.F42.Z3Tree.Checks.B19_39779
import Zimin.F42.Z3Tree.Checks.B19_39907
import Zimin.F42.Z3Tree.Checks.B19_40035
import Zimin.F42.Z3Tree.Checks.B19_40163
import Zimin.F42.Z3Tree.Checks.B19_40291
import Zimin.F42.Z3Tree.Checks.B19_40419

/-!
# Full tree — segment `SegB20_0` (length 20): the checked branches of the parents 37411 … 40546, live children below 54811

The interval of 24 check modules and `Branch20`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB20_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 54811 37411 40547 :=
  isem_trans (isem_of_brOkKN 54811 37411 64 Zimin.F42.Z3Full.Checks.Branch20.chunk_checked : ISem 54811 37411 37475) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_37475.chunk_sem : ISem 54811 37475 37603) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_37603.chunk_sem : ISem 54811 37603 37731) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_37731.chunk_sem : ISem 54811 37731 37859) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_37859.chunk_sem : ISem 54811 37859 37987) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_37987.chunk_sem : ISem 54811 37987 38115) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_38115.chunk_sem : ISem 54811 38115 38243) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_38243.chunk_sem : ISem 54811 38243 38371) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_38371.chunk_sem : ISem 54811 38371 38499) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_38499.chunk_sem : ISem 54811 38499 38627) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_38627.chunk_sem : ISem 54811 38627 38755) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_38755.chunk_sem : ISem 54811 38755 38883) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_38883.chunk_sem : ISem 54811 38883 39011) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39011.chunk_sem : ISem 54811 39011 39139) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39139.chunk_sem : ISem 54811 39139 39267) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39267.chunk_sem : ISem 54811 39267 39395) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39395.chunk_sem : ISem 54811 39395 39523) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39523.chunk_sem : ISem 54811 39523 39651) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39651.chunk_sem : ISem 54811 39651 39779) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39779.chunk_sem : ISem 54811 39779 39907) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_39907.chunk_sem : ISem 54811 39907 40035) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_40035.chunk_sem : ISem 54811 40035 40163) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_40163.chunk_sem : ISem 54811 40163 40291) (isem_trans (Zimin.F42.Z3Tree.Checks.B19_40291.chunk_sem : ISem 54811 40291 40419) (Zimin.F42.Z3Tree.Checks.B19_40419.chunk_sem : ISem 54811 40419 40547))))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB20_0
