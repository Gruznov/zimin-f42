import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B24_72391
import Zimin.F42.Z3Tree.Checks.B24_72423
import Zimin.F42.Z3Tree.Checks.B24_72455
import Zimin.F42.Z3Tree.Checks.B24_72487
import Zimin.F42.Z3Tree.Checks.B24_72519
import Zimin.F42.Z3Tree.Checks.B24_72551
import Zimin.F42.Z3Tree.Checks.B24_72583
import Zimin.F42.Z3Tree.Checks.B24_72615
import Zimin.F42.Z3Tree.Checks.B24_72647
import Zimin.F42.Z3Tree.Checks.B24_72679
import Zimin.F42.Z3Tree.Checks.B24_72711
import Zimin.F42.Z3Tree.Checks.B24_72743
import Zimin.F42.Z3Tree.Checks.B24_72775
import Zimin.F42.Z3Tree.Checks.B24_72807
import Zimin.F42.Z3Tree.Checks.B24_72839
import Zimin.F42.Z3Tree.Checks.B24_72871
import Zimin.F42.Z3Tree.Checks.B24_72903
import Zimin.F42.Z3Tree.Checks.B24_72935
import Zimin.F42.Z3Tree.Checks.B24_72967
import Zimin.F42.Z3Tree.Checks.B24_72999
import Zimin.F42.Z3Tree.Checks.B24_73031
import Zimin.F42.Z3Tree.Checks.B24_73063
import Zimin.F42.Z3Tree.Checks.B24_73095
import Zimin.F42.Z3Tree.Checks.B24_73127

/-!
# Full tree — segment `SegB25_0` (length 25): the checked branches of the parents 72391 … 73158, live children below 76469

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB25_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 76469 72391 73159 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B24_72391.chunk_sem : ISem 76469 72391 72423) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72423.chunk_sem : ISem 76469 72423 72455) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72455.chunk_sem : ISem 76469 72455 72487) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72487.chunk_sem : ISem 76469 72487 72519) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72519.chunk_sem : ISem 76469 72519 72551) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72551.chunk_sem : ISem 76469 72551 72583) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72583.chunk_sem : ISem 76469 72583 72615) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72615.chunk_sem : ISem 76469 72615 72647) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72647.chunk_sem : ISem 76469 72647 72679) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72679.chunk_sem : ISem 76469 72679 72711) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72711.chunk_sem : ISem 76469 72711 72743) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72743.chunk_sem : ISem 76469 72743 72775) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72775.chunk_sem : ISem 76469 72775 72807) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72807.chunk_sem : ISem 76469 72807 72839) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72839.chunk_sem : ISem 76469 72839 72871) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72871.chunk_sem : ISem 76469 72871 72903) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72903.chunk_sem : ISem 76469 72903 72935) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72935.chunk_sem : ISem 76469 72935 72967) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72967.chunk_sem : ISem 76469 72967 72999) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_72999.chunk_sem : ISem 76469 72999 73031) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73031.chunk_sem : ISem 76469 73031 73063) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73063.chunk_sem : ISem 76469 73063 73095) (isem_trans (Zimin.F42.Z3Tree.Checks.B24_73095.chunk_sem : ISem 76469 73095 73127) (Zimin.F42.Z3Tree.Checks.B24_73127.chunk_sem : ISem 76469 73127 73159)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB25_0
