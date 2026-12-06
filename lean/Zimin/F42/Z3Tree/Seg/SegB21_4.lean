import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B20_52435
import Zimin.F42.Z3Tree.Checks.B20_52499
import Zimin.F42.Z3Tree.Checks.B20_52563
import Zimin.F42.Z3Tree.Checks.B20_52627
import Zimin.F42.Z3Tree.Checks.B20_52691
import Zimin.F42.Z3Tree.Checks.B20_52755
import Zimin.F42.Z3Tree.Checks.B20_52819
import Zimin.F42.Z3Tree.Checks.B20_52883
import Zimin.F42.Z3Tree.Checks.B20_52947
import Zimin.F42.Z3Tree.Checks.B20_53011
import Zimin.F42.Z3Tree.Checks.B20_53075
import Zimin.F42.Z3Tree.Checks.B20_53139
import Zimin.F42.Z3Tree.Checks.B20_53203
import Zimin.F42.Z3Tree.Checks.B20_53267
import Zimin.F42.Z3Tree.Checks.B20_53331
import Zimin.F42.Z3Tree.Checks.B20_53395
import Zimin.F42.Z3Tree.Checks.B20_53459
import Zimin.F42.Z3Tree.Checks.B20_53523
import Zimin.F42.Z3Tree.Checks.B20_53587
import Zimin.F42.Z3Tree.Checks.B20_53651
import Zimin.F42.Z3Tree.Checks.B20_53715
import Zimin.F42.Z3Tree.Checks.B20_53779
import Zimin.F42.Z3Tree.Checks.B20_53843
import Zimin.F42.Z3Tree.Checks.B20_53907

/-!
# Full tree — segment `SegB21_4` (length 21): the checked branches of the parents 52435 … 53970, live children below 62275

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB21_4
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 62275 52435 53971 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B20_52435.chunk_sem : ISem 62275 52435 52499) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52499.chunk_sem : ISem 62275 52499 52563) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52563.chunk_sem : ISem 62275 52563 52627) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52627.chunk_sem : ISem 62275 52627 52691) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52691.chunk_sem : ISem 62275 52691 52755) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52755.chunk_sem : ISem 62275 52755 52819) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52819.chunk_sem : ISem 62275 52819 52883) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52883.chunk_sem : ISem 62275 52883 52947) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52947.chunk_sem : ISem 62275 52947 53011) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53011.chunk_sem : ISem 62275 53011 53075) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53075.chunk_sem : ISem 62275 53075 53139) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53139.chunk_sem : ISem 62275 53139 53203) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53203.chunk_sem : ISem 62275 53203 53267) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53267.chunk_sem : ISem 62275 53267 53331) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53331.chunk_sem : ISem 62275 53331 53395) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53395.chunk_sem : ISem 62275 53395 53459) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53459.chunk_sem : ISem 62275 53459 53523) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53523.chunk_sem : ISem 62275 53523 53587) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53587.chunk_sem : ISem 62275 53587 53651) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53651.chunk_sem : ISem 62275 53651 53715) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53715.chunk_sem : ISem 62275 53715 53779) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53779.chunk_sem : ISem 62275 53779 53843) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_53843.chunk_sem : ISem 62275 53843 53907) (Zimin.F42.Z3Tree.Checks.B20_53907.chunk_sem : ISem 62275 53907 53971)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB21_4
