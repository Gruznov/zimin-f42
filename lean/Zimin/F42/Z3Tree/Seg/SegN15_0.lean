import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N15_10263
import Zimin.F42.Z3Tree.Checks.N15_10391
import Zimin.F42.Z3Tree.Checks.N15_10519
import Zimin.F42.Z3Tree.Checks.N15_10647
import Zimin.F42.Z3Tree.Checks.N15_10775
import Zimin.F42.Z3Tree.Checks.N15_10903
import Zimin.F42.Z3Tree.Checks.N15_11031
import Zimin.F42.Z3Tree.Checks.N15_11159
import Zimin.F42.Z3Tree.Checks.N15_11287
import Zimin.F42.Z3Tree.Checks.N15_11415
import Zimin.F42.Z3Tree.Checks.N15_11543
import Zimin.F42.Z3Tree.Checks.N15_11671
import Zimin.F42.Z3Tree.Checks.N15_11799
import Zimin.F42.Z3Tree.Checks.N15_11927
import Zimin.F42.Z3Tree.Checks.N15_12055
import Zimin.F42.Z3Tree.Checks.N15_12183
import Zimin.F42.Z3Tree.Checks.N15_12311
import Zimin.F42.Z3Tree.Checks.N15_12439
import Zimin.F42.Z3Tree.Checks.N15_12567
import Zimin.F42.Z3Tree.Checks.N15_12695
import Zimin.F42.Z3Tree.Checks.N15_12823
import Zimin.F42.Z3Tree.Checks.N15_12951
import Zimin.F42.Z3Tree.Checks.N15_13079
import Zimin.F42.Z3Tree.Checks.N15_13207

/-!
# Full tree — segment `SegN15_0` (length 15): `node` on the IDs 10263 … 13334

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN15_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 10263 13335 :=
  good_trans (FullSem.good_of_checks303 10263 128 Zimin.F42.Z3Tree.Checks.N15_10263.chunk_checked : Good rows303 tails303 10263 10391) (good_trans (FullSem.good_of_checks303 10391 128 Zimin.F42.Z3Tree.Checks.N15_10391.chunk_checked : Good rows303 tails303 10391 10519) (good_trans (FullSem.good_of_checks303 10519 128 Zimin.F42.Z3Tree.Checks.N15_10519.chunk_checked : Good rows303 tails303 10519 10647) (good_trans (FullSem.good_of_checks303 10647 128 Zimin.F42.Z3Tree.Checks.N15_10647.chunk_checked : Good rows303 tails303 10647 10775) (good_trans (FullSem.good_of_checks303 10775 128 Zimin.F42.Z3Tree.Checks.N15_10775.chunk_checked : Good rows303 tails303 10775 10903) (good_trans (FullSem.good_of_checks303 10903 128 Zimin.F42.Z3Tree.Checks.N15_10903.chunk_checked : Good rows303 tails303 10903 11031) (good_trans (FullSem.good_of_checks303 11031 128 Zimin.F42.Z3Tree.Checks.N15_11031.chunk_checked : Good rows303 tails303 11031 11159) (good_trans (FullSem.good_of_checks303 11159 128 Zimin.F42.Z3Tree.Checks.N15_11159.chunk_checked : Good rows303 tails303 11159 11287) (good_trans (FullSem.good_of_checks303 11287 128 Zimin.F42.Z3Tree.Checks.N15_11287.chunk_checked : Good rows303 tails303 11287 11415) (good_trans (FullSem.good_of_checks303 11415 128 Zimin.F42.Z3Tree.Checks.N15_11415.chunk_checked : Good rows303 tails303 11415 11543) (good_trans (FullSem.good_of_checks303 11543 128 Zimin.F42.Z3Tree.Checks.N15_11543.chunk_checked : Good rows303 tails303 11543 11671) (good_trans (FullSem.good_of_checks303 11671 128 Zimin.F42.Z3Tree.Checks.N15_11671.chunk_checked : Good rows303 tails303 11671 11799) (good_trans (FullSem.good_of_checks303 11799 128 Zimin.F42.Z3Tree.Checks.N15_11799.chunk_checked : Good rows303 tails303 11799 11927) (good_trans (FullSem.good_of_checks303 11927 128 Zimin.F42.Z3Tree.Checks.N15_11927.chunk_checked : Good rows303 tails303 11927 12055) (good_trans (FullSem.good_of_checks303 12055 128 Zimin.F42.Z3Tree.Checks.N15_12055.chunk_checked : Good rows303 tails303 12055 12183) (good_trans (FullSem.good_of_checks303 12183 128 Zimin.F42.Z3Tree.Checks.N15_12183.chunk_checked : Good rows303 tails303 12183 12311) (good_trans (FullSem.good_of_checks303 12311 128 Zimin.F42.Z3Tree.Checks.N15_12311.chunk_checked : Good rows303 tails303 12311 12439) (good_trans (FullSem.good_of_checks303 12439 128 Zimin.F42.Z3Tree.Checks.N15_12439.chunk_checked : Good rows303 tails303 12439 12567) (good_trans (FullSem.good_of_checks303 12567 128 Zimin.F42.Z3Tree.Checks.N15_12567.chunk_checked : Good rows303 tails303 12567 12695) (good_trans (FullSem.good_of_checks303 12695 128 Zimin.F42.Z3Tree.Checks.N15_12695.chunk_checked : Good rows303 tails303 12695 12823) (good_trans (FullSem.good_of_checks303 12823 128 Zimin.F42.Z3Tree.Checks.N15_12823.chunk_checked : Good rows303 tails303 12823 12951) (good_trans (FullSem.good_of_checks303 12951 128 Zimin.F42.Z3Tree.Checks.N15_12951.chunk_checked : Good rows303 tails303 12951 13079) (good_trans (FullSem.good_of_checks303 13079 128 Zimin.F42.Z3Tree.Checks.N15_13079.chunk_checked : Good rows303 tails303 13079 13207) (FullSem.good_of_checks303 13207 128 Zimin.F42.Z3Tree.Checks.N15_13207.chunk_checked : Good rows303 tails303 13207 13335)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN15_0
