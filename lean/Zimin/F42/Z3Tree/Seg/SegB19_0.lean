import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B18_28897
import Zimin.F42.Z3Tree.Checks.B18_29025
import Zimin.F42.Z3Tree.Checks.B18_29153
import Zimin.F42.Z3Tree.Checks.B18_29281
import Zimin.F42.Z3Tree.Checks.B18_29409
import Zimin.F42.Z3Tree.Checks.B18_29537
import Zimin.F42.Z3Tree.Checks.B18_29665
import Zimin.F42.Z3Tree.Checks.B18_29793
import Zimin.F42.Z3Tree.Checks.B18_29921
import Zimin.F42.Z3Tree.Checks.B18_30049
import Zimin.F42.Z3Tree.Checks.B18_30177
import Zimin.F42.Z3Tree.Checks.B18_30305
import Zimin.F42.Z3Tree.Checks.B18_30433
import Zimin.F42.Z3Tree.Checks.B18_30561
import Zimin.F42.Z3Tree.Checks.B18_30689
import Zimin.F42.Z3Tree.Checks.B18_30817
import Zimin.F42.Z3Tree.Checks.B18_30945
import Zimin.F42.Z3Tree.Checks.B18_31073
import Zimin.F42.Z3Tree.Checks.B18_31201
import Zimin.F42.Z3Tree.Checks.B18_31329
import Zimin.F42.Z3Tree.Checks.B18_31457
import Zimin.F42.Z3Tree.Checks.B18_31585
import Zimin.F42.Z3Tree.Checks.B18_31713
import Zimin.F42.Z3Tree.Checks.B18_31841

/-!
# Full tree — segment `SegB19_0` (length 19): the checked branches of the parents 28897 … 31968, live children below 46291

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB19_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 46291 28897 31969 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B18_28897.chunk_sem : ISem 46291 28897 29025) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29025.chunk_sem : ISem 46291 29025 29153) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29153.chunk_sem : ISem 46291 29153 29281) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29281.chunk_sem : ISem 46291 29281 29409) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29409.chunk_sem : ISem 46291 29409 29537) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29537.chunk_sem : ISem 46291 29537 29665) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29665.chunk_sem : ISem 46291 29665 29793) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29793.chunk_sem : ISem 46291 29793 29921) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_29921.chunk_sem : ISem 46291 29921 30049) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30049.chunk_sem : ISem 46291 30049 30177) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30177.chunk_sem : ISem 46291 30177 30305) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30305.chunk_sem : ISem 46291 30305 30433) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30433.chunk_sem : ISem 46291 30433 30561) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30561.chunk_sem : ISem 46291 30561 30689) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30689.chunk_sem : ISem 46291 30689 30817) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30817.chunk_sem : ISem 46291 30817 30945) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_30945.chunk_sem : ISem 46291 30945 31073) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_31073.chunk_sem : ISem 46291 31073 31201) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_31201.chunk_sem : ISem 46291 31201 31329) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_31329.chunk_sem : ISem 46291 31329 31457) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_31457.chunk_sem : ISem 46291 31457 31585) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_31585.chunk_sem : ISem 46291 31585 31713) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_31713.chunk_sem : ISem 46291 31713 31841) (Zimin.F42.Z3Tree.Checks.B18_31841.chunk_sem : ISem 46291 31841 31969)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB19_0
