import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B16_15115
import Zimin.F42.Z3Tree.Checks.B16_15243
import Zimin.F42.Z3Tree.Checks.B16_15371
import Zimin.F42.Z3Tree.Checks.B16_15499
import Zimin.F42.Z3Tree.Checks.B16_15627
import Zimin.F42.Z3Tree.Checks.B16_15755
import Zimin.F42.Z3Tree.Checks.B16_15883
import Zimin.F42.Z3Tree.Checks.B16_16011
import Zimin.F42.Z3Tree.Checks.B16_16139
import Zimin.F42.Z3Tree.Checks.B16_16267
import Zimin.F42.Z3Tree.Checks.B16_16395
import Zimin.F42.Z3Tree.Checks.B16_16523
import Zimin.F42.Z3Tree.Checks.B16_16651
import Zimin.F42.Z3Tree.Checks.B16_16779
import Zimin.F42.Z3Tree.Checks.B16_16907
import Zimin.F42.Z3Tree.Checks.B16_17035
import Zimin.F42.Z3Tree.Checks.B16_17163
import Zimin.F42.Z3Tree.Checks.B16_17291
import Zimin.F42.Z3Tree.Checks.B16_17419
import Zimin.F42.Z3Tree.Checks.B16_17547
import Zimin.F42.Z3Tree.Checks.B16_17675
import Zimin.F42.Z3Tree.Checks.B16_17803
import Zimin.F42.Z3Tree.Checks.B16_17931
import Zimin.F42.Z3Tree.Checks.B16_18059

/-!
# Full tree — segment `SegB17_0` (length 17): the checked branches of the parents 15115 … 18186, live children below 28897

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB17_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 28897 15115 18187 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B16_15115.chunk_sem : ISem 28897 15115 15243) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_15243.chunk_sem : ISem 28897 15243 15371) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_15371.chunk_sem : ISem 28897 15371 15499) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_15499.chunk_sem : ISem 28897 15499 15627) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_15627.chunk_sem : ISem 28897 15627 15755) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_15755.chunk_sem : ISem 28897 15755 15883) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_15883.chunk_sem : ISem 28897 15883 16011) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16011.chunk_sem : ISem 28897 16011 16139) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16139.chunk_sem : ISem 28897 16139 16267) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16267.chunk_sem : ISem 28897 16267 16395) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16395.chunk_sem : ISem 28897 16395 16523) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16523.chunk_sem : ISem 28897 16523 16651) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16651.chunk_sem : ISem 28897 16651 16779) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16779.chunk_sem : ISem 28897 16779 16907) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_16907.chunk_sem : ISem 28897 16907 17035) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17035.chunk_sem : ISem 28897 17035 17163) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17163.chunk_sem : ISem 28897 17163 17291) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17291.chunk_sem : ISem 28897 17291 17419) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17419.chunk_sem : ISem 28897 17419 17547) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17547.chunk_sem : ISem 28897 17547 17675) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17675.chunk_sem : ISem 28897 17675 17803) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17803.chunk_sem : ISem 28897 17803 17931) (isem_trans (Zimin.F42.Z3Tree.Checks.B16_17931.chunk_sem : ISem 28897 17931 18059) (Zimin.F42.Z3Tree.Checks.B16_18059.chunk_sem : ISem 28897 18059 18187)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB17_0
