import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Branch16
import Zimin.F42.Z3Tree.Checks.B15_10391
import Zimin.F42.Z3Tree.Checks.B15_10519
import Zimin.F42.Z3Tree.Checks.B15_10647
import Zimin.F42.Z3Tree.Checks.B15_10775
import Zimin.F42.Z3Tree.Checks.B15_10903
import Zimin.F42.Z3Tree.Checks.B15_11031
import Zimin.F42.Z3Tree.Checks.B15_11159
import Zimin.F42.Z3Tree.Checks.B15_11287
import Zimin.F42.Z3Tree.Checks.B15_11415
import Zimin.F42.Z3Tree.Checks.B15_11543
import Zimin.F42.Z3Tree.Checks.B15_11671
import Zimin.F42.Z3Tree.Checks.B15_11799
import Zimin.F42.Z3Tree.Checks.B15_11927
import Zimin.F42.Z3Tree.Checks.B15_12055
import Zimin.F42.Z3Tree.Checks.B15_12183
import Zimin.F42.Z3Tree.Checks.B15_12311
import Zimin.F42.Z3Tree.Checks.B15_12439
import Zimin.F42.Z3Tree.Checks.B15_12567
import Zimin.F42.Z3Tree.Checks.B15_12695
import Zimin.F42.Z3Tree.Checks.B15_12823
import Zimin.F42.Z3Tree.Checks.B15_12951
import Zimin.F42.Z3Tree.Checks.B15_13079
import Zimin.F42.Z3Tree.Checks.B15_13207
import Zimin.F42.Z3Tree.Checks.B15_13335

/-!
# Full tree — segment `SegB16_0` (length 16): the checked branches of the parents 10263 … 13462, live children below 21353

The interval of 24 check modules and `Branch16`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB16_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 21353 10263 13463 :=
  isem_trans (isem_of_brOkKN 21353 10263 128 Zimin.F42.Z3Full.Checks.Branch16.chunk_checked : ISem 21353 10263 10391) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_10391.chunk_sem : ISem 21353 10391 10519) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_10519.chunk_sem : ISem 21353 10519 10647) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_10647.chunk_sem : ISem 21353 10647 10775) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_10775.chunk_sem : ISem 21353 10775 10903) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_10903.chunk_sem : ISem 21353 10903 11031) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11031.chunk_sem : ISem 21353 11031 11159) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11159.chunk_sem : ISem 21353 11159 11287) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11287.chunk_sem : ISem 21353 11287 11415) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11415.chunk_sem : ISem 21353 11415 11543) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11543.chunk_sem : ISem 21353 11543 11671) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11671.chunk_sem : ISem 21353 11671 11799) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11799.chunk_sem : ISem 21353 11799 11927) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_11927.chunk_sem : ISem 21353 11927 12055) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12055.chunk_sem : ISem 21353 12055 12183) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12183.chunk_sem : ISem 21353 12183 12311) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12311.chunk_sem : ISem 21353 12311 12439) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12439.chunk_sem : ISem 21353 12439 12567) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12567.chunk_sem : ISem 21353 12567 12695) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12695.chunk_sem : ISem 21353 12695 12823) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12823.chunk_sem : ISem 21353 12823 12951) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_12951.chunk_sem : ISem 21353 12951 13079) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_13079.chunk_sem : ISem 21353 13079 13207) (isem_trans (Zimin.F42.Z3Tree.Checks.B15_13207.chunk_sem : ISem 21353 13207 13335) (Zimin.F42.Z3Tree.Checks.B15_13335.chunk_sem : ISem 21353 13335 13463))))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB16_0
