import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B24_73927
import Zimin.F42.Z3Tree.Checks.B24_73959
import Zimin.F42.Z3Tree.Checks.B24_73991
import Zimin.F42.Z3Tree.Checks.B24_74023
import Zimin.F42.Z3Tree.Checks.B24_74055
import Zimin.F42.Z3Tree.Checks.B24_74087
import Zimin.F42.Z3Tree.Checks.B24_74119
import Zimin.F42.Z3Tree.Checks.B24_74151
import Zimin.F42.Z3Tree.Checks.B24_74183
import Zimin.F42.Z3Tree.Checks.B24_74215
import Zimin.F42.Z3Tree.Checks.B24_74247
import Zimin.F42.Z3Tree.Checks.B24_74279
import Zimin.F42.Z3Tree.Checks.B24_74311
import Zimin.F42.Z3Tree.Checks.B24_74343
import Zimin.F42.Z3Tree.Checks.B24_74375
import Zimin.F42.Z3Tree.Checks.B24_74407
import Zimin.F42.Z3Tree.Checks.B24_74439
import Zimin.F42.Z3Tree.Checks.B24_74471
import Zimin.F42.Z3Tree.Checks.B24_74503
import Zimin.F42.Z3Tree.Checks.B24_74535
import Zimin.F42.Z3Tree.Checks.B24_74567
import Zimin.F42.Z3Tree.Checks.B24_74599
import Zimin.F42.Z3Tree.Checks.B24_74631
import Zimin.F42.Z3Tree.Checks.B24_74663

/-!
# Full tree — segment `SegB25_2` (length 25): the checked branches of the parents 73927 … 74694, live children below 76469

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB25_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 76469 73927 74695 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B24_73927.chunk_sem : ISem 76469 73927 73959) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73959.chunk_sem : ISem 76469 73959 73991) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73991.chunk_sem : ISem 76469 73991 74023) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74023.chunk_sem : ISem 76469 74023 74055) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74055.chunk_sem : ISem 76469 74055 74087) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74087.chunk_sem : ISem 76469 74087 74119) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74119.chunk_sem : ISem 76469 74119 74151) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74151.chunk_sem : ISem 76469 74151 74183) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74183.chunk_sem : ISem 76469 74183 74215) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74215.chunk_sem : ISem 76469 74215 74247) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74247.chunk_sem : ISem 76469 74247 74279) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74279.chunk_sem : ISem 76469 74279 74311) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74311.chunk_sem : ISem 76469 74311 74343) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74343.chunk_sem : ISem 76469 74343 74375) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74375.chunk_sem : ISem 76469 74375 74407) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74407.chunk_sem : ISem 76469 74407 74439) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74439.chunk_sem : ISem 76469 74439 74471) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74471.chunk_sem : ISem 76469 74471 74503) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74503.chunk_sem : ISem 76469 74503 74535) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74535.chunk_sem : ISem 76469 74535 74567) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74567.chunk_sem : ISem 76469 74567 74599) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74599.chunk_sem : ISem 76469 74599 74631) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_74631.chunk_sem : ISem 76469 74631 74663) (Zimin.F42.Z3Tree.Checks.B24_74663.chunk_sem : ISem 76469 74663 74695)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB25_2
