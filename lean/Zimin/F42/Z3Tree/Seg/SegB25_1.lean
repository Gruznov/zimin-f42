import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B24_73159
import Zimin.F42.Z3Tree.Checks.B24_73191
import Zimin.F42.Z3Tree.Checks.B24_73223
import Zimin.F42.Z3Tree.Checks.B24_73255
import Zimin.F42.Z3Tree.Checks.B24_73287
import Zimin.F42.Z3Tree.Checks.B24_73319
import Zimin.F42.Z3Tree.Checks.B24_73351
import Zimin.F42.Z3Tree.Checks.B24_73383
import Zimin.F42.Z3Tree.Checks.B24_73415
import Zimin.F42.Z3Tree.Checks.B24_73447
import Zimin.F42.Z3Tree.Checks.B24_73479
import Zimin.F42.Z3Tree.Checks.B24_73511
import Zimin.F42.Z3Tree.Checks.B24_73543
import Zimin.F42.Z3Tree.Checks.B24_73575
import Zimin.F42.Z3Tree.Checks.B24_73607
import Zimin.F42.Z3Tree.Checks.B24_73639
import Zimin.F42.Z3Tree.Checks.B24_73671
import Zimin.F42.Z3Tree.Checks.B24_73703
import Zimin.F42.Z3Tree.Checks.B24_73735
import Zimin.F42.Z3Tree.Checks.B24_73767
import Zimin.F42.Z3Tree.Checks.B24_73799
import Zimin.F42.Z3Tree.Checks.B24_73831
import Zimin.F42.Z3Tree.Checks.B24_73863
import Zimin.F42.Z3Tree.Checks.B24_73895

/-!
# Full tree — segment `SegB25_1` (length 25): the checked branches of the parents 73159 … 73926, live children below 76469

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB25_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 76469 73159 73927 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B24_73159.chunk_sem : ISem 76469 73159 73191) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73191.chunk_sem : ISem 76469 73191 73223) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73223.chunk_sem : ISem 76469 73223 73255) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73255.chunk_sem : ISem 76469 73255 73287) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73287.chunk_sem : ISem 76469 73287 73319) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73319.chunk_sem : ISem 76469 73319 73351) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73351.chunk_sem : ISem 76469 73351 73383) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73383.chunk_sem : ISem 76469 73383 73415) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73415.chunk_sem : ISem 76469 73415 73447) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73447.chunk_sem : ISem 76469 73447 73479) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73479.chunk_sem : ISem 76469 73479 73511) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73511.chunk_sem : ISem 76469 73511 73543) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73543.chunk_sem : ISem 76469 73543 73575) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73575.chunk_sem : ISem 76469 73575 73607) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73607.chunk_sem : ISem 76469 73607 73639) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73639.chunk_sem : ISem 76469 73639 73671) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73671.chunk_sem : ISem 76469 73671 73703) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73703.chunk_sem : ISem 76469 73703 73735) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73735.chunk_sem : ISem 76469 73735 73767) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73767.chunk_sem : ISem 76469 73767 73799) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73799.chunk_sem : ISem 76469 73799 73831) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73831.chunk_sem : ISem 76469 73831 73863) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73863.chunk_sem : ISem 76469 73863 73895) (Zimin.F42.Z3Tree.Checks.B24_73895.chunk_sem : ISem 76469 73895 73927)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB25_1
