import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B18_31969
import Zimin.F42.Z3Tree.Checks.B18_32097
import Zimin.F42.Z3Tree.Checks.B18_32225
import Zimin.F42.Z3Tree.Checks.B18_32353
import Zimin.F42.Z3Tree.Checks.B18_32481
import Zimin.F42.Z3Tree.Checks.B18_32609
import Zimin.F42.Z3Tree.Checks.B18_32737
import Zimin.F42.Z3Tree.Checks.B18_32865
import Zimin.F42.Z3Tree.Checks.B18_32993
import Zimin.F42.Z3Tree.Checks.B18_33121
import Zimin.F42.Z3Tree.Checks.B18_33249
import Zimin.F42.Z3Tree.Checks.B18_33377
import Zimin.F42.Z3Tree.Checks.B18_33505
import Zimin.F42.Z3Tree.Checks.B18_33633
import Zimin.F42.Z3Tree.Checks.B18_33761
import Zimin.F42.Z3Tree.Checks.B18_33889
import Zimin.F42.Z3Tree.Checks.B18_34017
import Zimin.F42.Z3Tree.Checks.B18_34145
import Zimin.F42.Z3Tree.Checks.B18_34273
import Zimin.F42.Z3Tree.Checks.B18_34401
import Zimin.F42.Z3Tree.Checks.B18_34529
import Zimin.F42.Z3Tree.Checks.B18_34657
import Zimin.F42.Z3Tree.Checks.B18_34785
import Zimin.F42.Z3Tree.Checks.B18_34913

/-!
# Full tree — segment `SegB19_1` (length 19): the checked branches of the parents 31969 … 35040, live children below 46291

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB19_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 46291 31969 35041 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B18_31969.chunk_sem : ISem 46291 31969 32097) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32097.chunk_sem : ISem 46291 32097 32225) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32225.chunk_sem : ISem 46291 32225 32353) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32353.chunk_sem : ISem 46291 32353 32481) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32481.chunk_sem : ISem 46291 32481 32609) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32609.chunk_sem : ISem 46291 32609 32737) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32737.chunk_sem : ISem 46291 32737 32865) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32865.chunk_sem : ISem 46291 32865 32993) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_32993.chunk_sem : ISem 46291 32993 33121) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_33121.chunk_sem : ISem 46291 33121 33249) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_33249.chunk_sem : ISem 46291 33249 33377) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_33377.chunk_sem : ISem 46291 33377 33505) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_33505.chunk_sem : ISem 46291 33505 33633) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_33633.chunk_sem : ISem 46291 33633 33761) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_33761.chunk_sem : ISem 46291 33761 33889) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_33889.chunk_sem : ISem 46291 33889 34017) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_34017.chunk_sem : ISem 46291 34017 34145) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_34145.chunk_sem : ISem 46291 34145 34273) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_34273.chunk_sem : ISem 46291 34273 34401) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_34401.chunk_sem : ISem 46291 34401 34529) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_34529.chunk_sem : ISem 46291 34529 34657) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_34657.chunk_sem : ISem 46291 34657 34785) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_34785.chunk_sem : ISem 46291 34785 34913) (Zimin.F42.Z3Tree.Checks.B18_34913.chunk_sem : ISem 46291 34913 35041)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB19_1
