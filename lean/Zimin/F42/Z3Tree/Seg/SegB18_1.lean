import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B17_24425
import Zimin.F42.Z3Tree.Checks.B17_24553
import Zimin.F42.Z3Tree.Checks.B17_24681
import Zimin.F42.Z3Tree.Checks.B17_24809
import Zimin.F42.Z3Tree.Checks.B17_24937
import Zimin.F42.Z3Tree.Checks.B17_25065
import Zimin.F42.Z3Tree.Checks.B17_25193
import Zimin.F42.Z3Tree.Checks.B17_25321
import Zimin.F42.Z3Tree.Checks.B17_25449
import Zimin.F42.Z3Tree.Checks.B17_25577
import Zimin.F42.Z3Tree.Checks.B17_25705
import Zimin.F42.Z3Tree.Checks.B17_25833
import Zimin.F42.Z3Tree.Checks.B17_25961
import Zimin.F42.Z3Tree.Checks.B17_26089
import Zimin.F42.Z3Tree.Checks.B17_26217
import Zimin.F42.Z3Tree.Checks.B17_26345
import Zimin.F42.Z3Tree.Checks.B17_26473
import Zimin.F42.Z3Tree.Checks.B17_26601
import Zimin.F42.Z3Tree.Checks.B17_26729
import Zimin.F42.Z3Tree.Checks.B17_26857
import Zimin.F42.Z3Tree.Checks.B17_26985
import Zimin.F42.Z3Tree.Checks.B17_27113
import Zimin.F42.Z3Tree.Checks.B17_27241
import Zimin.F42.Z3Tree.Checks.B17_27369

/-!
# Full tree — segment `SegB18_1` (length 18): the checked branches of the parents 24425 … 27496, live children below 37411

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB18_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 37411 24425 27497 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B17_24425.chunk_sem : ISem 37411 24425 24553) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_24553.chunk_sem : ISem 37411 24553 24681) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_24681.chunk_sem : ISem 37411 24681 24809) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_24809.chunk_sem : ISem 37411 24809 24937) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_24937.chunk_sem : ISem 37411 24937 25065) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25065.chunk_sem : ISem 37411 25065 25193) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25193.chunk_sem : ISem 37411 25193 25321) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25321.chunk_sem : ISem 37411 25321 25449) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25449.chunk_sem : ISem 37411 25449 25577) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25577.chunk_sem : ISem 37411 25577 25705) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25705.chunk_sem : ISem 37411 25705 25833) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25833.chunk_sem : ISem 37411 25833 25961) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_25961.chunk_sem : ISem 37411 25961 26089) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26089.chunk_sem : ISem 37411 26089 26217) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26217.chunk_sem : ISem 37411 26217 26345) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26345.chunk_sem : ISem 37411 26345 26473) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26473.chunk_sem : ISem 37411 26473 26601) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26601.chunk_sem : ISem 37411 26601 26729) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26729.chunk_sem : ISem 37411 26729 26857) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26857.chunk_sem : ISem 37411 26857 26985) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_26985.chunk_sem : ISem 37411 26985 27113) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_27113.chunk_sem : ISem 37411 27113 27241) (isem_trans (Zimin.F42.Z3Tree.Checks.B17_27241.chunk_sem : ISem 37411 27241 27369) (Zimin.F42.Z3Tree.Checks.B17_27369.chunk_sem : ISem 37411 27369 27497)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB18_1
