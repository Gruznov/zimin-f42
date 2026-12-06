import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B20_50899
import Zimin.F42.Z3Tree.Checks.B20_50963
import Zimin.F42.Z3Tree.Checks.B20_51027
import Zimin.F42.Z3Tree.Checks.B20_51091
import Zimin.F42.Z3Tree.Checks.B20_51155
import Zimin.F42.Z3Tree.Checks.B20_51219
import Zimin.F42.Z3Tree.Checks.B20_51283
import Zimin.F42.Z3Tree.Checks.B20_51347
import Zimin.F42.Z3Tree.Checks.B20_51411
import Zimin.F42.Z3Tree.Checks.B20_51475
import Zimin.F42.Z3Tree.Checks.B20_51539
import Zimin.F42.Z3Tree.Checks.B20_51603
import Zimin.F42.Z3Tree.Checks.B20_51667
import Zimin.F42.Z3Tree.Checks.B20_51731
import Zimin.F42.Z3Tree.Checks.B20_51795
import Zimin.F42.Z3Tree.Checks.B20_51859
import Zimin.F42.Z3Tree.Checks.B20_51923
import Zimin.F42.Z3Tree.Checks.B20_51987
import Zimin.F42.Z3Tree.Checks.B20_52051
import Zimin.F42.Z3Tree.Checks.B20_52115
import Zimin.F42.Z3Tree.Checks.B20_52179
import Zimin.F42.Z3Tree.Checks.B20_52243
import Zimin.F42.Z3Tree.Checks.B20_52307
import Zimin.F42.Z3Tree.Checks.B20_52371

/-!
# Full tree — segment `SegB21_3` (length 21): the checked branches of the parents 50899 … 52434, live children below 62275

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB21_3
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 62275 50899 52435 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B20_50899.chunk_sem : ISem 62275 50899 50963) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50963.chunk_sem : ISem 62275 50963 51027) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51027.chunk_sem : ISem 62275 51027 51091) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51091.chunk_sem : ISem 62275 51091 51155) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51155.chunk_sem : ISem 62275 51155 51219) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51219.chunk_sem : ISem 62275 51219 51283) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51283.chunk_sem : ISem 62275 51283 51347) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51347.chunk_sem : ISem 62275 51347 51411) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51411.chunk_sem : ISem 62275 51411 51475) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51475.chunk_sem : ISem 62275 51475 51539) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51539.chunk_sem : ISem 62275 51539 51603) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51603.chunk_sem : ISem 62275 51603 51667) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51667.chunk_sem : ISem 62275 51667 51731) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51731.chunk_sem : ISem 62275 51731 51795) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51795.chunk_sem : ISem 62275 51795 51859) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51859.chunk_sem : ISem 62275 51859 51923) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51923.chunk_sem : ISem 62275 51923 51987) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_51987.chunk_sem : ISem 62275 51987 52051) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52051.chunk_sem : ISem 62275 52051 52115) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52115.chunk_sem : ISem 62275 52115 52179) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52179.chunk_sem : ISem 62275 52179 52243) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52243.chunk_sem : ISem 62275 52243 52307) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_52307.chunk_sem : ISem 62275 52307 52371) (Zimin.F42.Z3Tree.Checks.B20_52371.chunk_sem : ISem 62275 52371 52435)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB21_3
