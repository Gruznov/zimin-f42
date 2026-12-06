import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B12_02559
import Zimin.F42.Z3Tree.Checks.B12_02687
import Zimin.F42.Z3Tree.Checks.B12_02815
import Zimin.F42.Z3Tree.Checks.B12_02943
import Zimin.F42.Z3Tree.Checks.B12_03071
import Zimin.F42.Z3Tree.Checks.B12_03199
import Zimin.F42.Z3Tree.Checks.B12_03327
import Zimin.F42.Z3Tree.Checks.B12_03455
import Zimin.F42.Z3Tree.Checks.B12_03583
import Zimin.F42.Z3Tree.Checks.B12_03711
import Zimin.F42.Z3Tree.Checks.B12_03839
import Zimin.F42.Z3Tree.Checks.B12_03967
import Zimin.F42.Z3Tree.Checks.B12_04095

/-!
# Full tree — segment `SegB13_0` (length 13): the checked branches of the parents 2559 … 4218, live children below 6703

The interval of 13 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB13_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 6703 2559 4219 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B12_02559.chunk_sem : ISem 6703 2559 2687) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_02687.chunk_sem : ISem 6703 2687 2815) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_02815.chunk_sem : ISem 6703 2815 2943) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_02943.chunk_sem : ISem 6703 2943 3071) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03071.chunk_sem : ISem 6703 3071 3199) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03199.chunk_sem : ISem 6703 3199 3327) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03327.chunk_sem : ISem 6703 3327 3455) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03455.chunk_sem : ISem 6703 3455 3583) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03583.chunk_sem : ISem 6703 3583 3711) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03711.chunk_sem : ISem 6703 3711 3839) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03839.chunk_sem : ISem 6703 3839 3967) (isem_trans (Zimin.F42.Z3Tree.Checks.B12_03967.chunk_sem : ISem 6703 3967 4095) (Zimin.F42.Z3Tree.Checks.B12_04095.chunk_sem : ISem 6703 4095 4219))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB13_0
