import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B20_49363
import Zimin.F42.Z3Tree.Checks.B20_49427
import Zimin.F42.Z3Tree.Checks.B20_49491
import Zimin.F42.Z3Tree.Checks.B20_49555
import Zimin.F42.Z3Tree.Checks.B20_49619
import Zimin.F42.Z3Tree.Checks.B20_49683
import Zimin.F42.Z3Tree.Checks.B20_49747
import Zimin.F42.Z3Tree.Checks.B20_49811
import Zimin.F42.Z3Tree.Checks.B20_49875
import Zimin.F42.Z3Tree.Checks.B20_49939
import Zimin.F42.Z3Tree.Checks.B20_50003
import Zimin.F42.Z3Tree.Checks.B20_50067
import Zimin.F42.Z3Tree.Checks.B20_50131
import Zimin.F42.Z3Tree.Checks.B20_50195
import Zimin.F42.Z3Tree.Checks.B20_50259
import Zimin.F42.Z3Tree.Checks.B20_50323
import Zimin.F42.Z3Tree.Checks.B20_50387
import Zimin.F42.Z3Tree.Checks.B20_50451
import Zimin.F42.Z3Tree.Checks.B20_50515
import Zimin.F42.Z3Tree.Checks.B20_50579
import Zimin.F42.Z3Tree.Checks.B20_50643
import Zimin.F42.Z3Tree.Checks.B20_50707
import Zimin.F42.Z3Tree.Checks.B20_50771
import Zimin.F42.Z3Tree.Checks.B20_50835

/-!
# Full tree — segment `SegB21_2` (length 21): the checked branches of the parents 49363 … 50898, live children below 62275

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB21_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 62275 49363 50899 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B20_49363.chunk_sem : ISem 62275 49363 49427) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49427.chunk_sem : ISem 62275 49427 49491) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49491.chunk_sem : ISem 62275 49491 49555) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49555.chunk_sem : ISem 62275 49555 49619) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49619.chunk_sem : ISem 62275 49619 49683) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49683.chunk_sem : ISem 62275 49683 49747) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49747.chunk_sem : ISem 62275 49747 49811) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49811.chunk_sem : ISem 62275 49811 49875) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49875.chunk_sem : ISem 62275 49875 49939) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_49939.chunk_sem : ISem 62275 49939 50003) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50003.chunk_sem : ISem 62275 50003 50067) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50067.chunk_sem : ISem 62275 50067 50131) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50131.chunk_sem : ISem 62275 50131 50195) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50195.chunk_sem : ISem 62275 50195 50259) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50259.chunk_sem : ISem 62275 50259 50323) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50323.chunk_sem : ISem 62275 50323 50387) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50387.chunk_sem : ISem 62275 50387 50451) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50451.chunk_sem : ISem 62275 50451 50515) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50515.chunk_sem : ISem 62275 50515 50579) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50579.chunk_sem : ISem 62275 50579 50643) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50643.chunk_sem : ISem 62275 50643 50707) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50707.chunk_sem : ISem 62275 50707 50771) (isem_trans (Zimin.F42.Z3Tree.Checks.B20_50771.chunk_sem : ISem 62275 50771 50835) (Zimin.F42.Z3Tree.Checks.B20_50835.chunk_sem : ISem 62275 50835 50899)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB21_2
