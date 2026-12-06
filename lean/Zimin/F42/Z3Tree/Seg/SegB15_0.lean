import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B14_06703
import Zimin.F42.Z3Tree.Checks.B14_06831
import Zimin.F42.Z3Tree.Checks.B14_06959
import Zimin.F42.Z3Tree.Checks.B14_07087
import Zimin.F42.Z3Tree.Checks.B14_07215
import Zimin.F42.Z3Tree.Checks.B14_07343
import Zimin.F42.Z3Tree.Checks.B14_07471
import Zimin.F42.Z3Tree.Checks.B14_07599
import Zimin.F42.Z3Tree.Checks.B14_07727
import Zimin.F42.Z3Tree.Checks.B14_07855
import Zimin.F42.Z3Tree.Checks.B14_07983
import Zimin.F42.Z3Tree.Checks.B14_08111
import Zimin.F42.Z3Tree.Checks.B14_08239
import Zimin.F42.Z3Tree.Checks.B14_08367
import Zimin.F42.Z3Tree.Checks.B14_08495
import Zimin.F42.Z3Tree.Checks.B14_08623
import Zimin.F42.Z3Tree.Checks.B14_08751
import Zimin.F42.Z3Tree.Checks.B14_08879
import Zimin.F42.Z3Tree.Checks.B14_09007
import Zimin.F42.Z3Tree.Checks.B14_09135
import Zimin.F42.Z3Tree.Checks.B14_09263
import Zimin.F42.Z3Tree.Checks.B14_09391
import Zimin.F42.Z3Tree.Checks.B14_09519
import Zimin.F42.Z3Tree.Checks.B14_09647

/-!
# Full tree — segment `SegB15_0` (length 15): the checked branches of the parents 6703 … 9774, live children below 15115

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB15_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 15115 6703 9775 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B14_06703.chunk_sem : ISem 15115 6703 6831) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_06831.chunk_sem : ISem 15115 6831 6959) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_06959.chunk_sem : ISem 15115 6959 7087) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07087.chunk_sem : ISem 15115 7087 7215) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07215.chunk_sem : ISem 15115 7215 7343) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07343.chunk_sem : ISem 15115 7343 7471) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07471.chunk_sem : ISem 15115 7471 7599) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07599.chunk_sem : ISem 15115 7599 7727) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07727.chunk_sem : ISem 15115 7727 7855) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07855.chunk_sem : ISem 15115 7855 7983) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_07983.chunk_sem : ISem 15115 7983 8111) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_08111.chunk_sem : ISem 15115 8111 8239) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_08239.chunk_sem : ISem 15115 8239 8367) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_08367.chunk_sem : ISem 15115 8367 8495) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_08495.chunk_sem : ISem 15115 8495 8623) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_08623.chunk_sem : ISem 15115 8623 8751) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_08751.chunk_sem : ISem 15115 8751 8879) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_08879.chunk_sem : ISem 15115 8879 9007) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_09007.chunk_sem : ISem 15115 9007 9135) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_09135.chunk_sem : ISem 15115 9135 9263) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_09263.chunk_sem : ISem 15115 9263 9391) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_09391.chunk_sem : ISem 15115 9391 9519) (isem_trans (Zimin.F42.Z3Tree.Checks.B14_09519.chunk_sem : ISem 15115 9519 9647) (Zimin.F42.Z3Tree.Checks.B14_09647.chunk_sem : ISem 15115 9647 9775)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB15_0
