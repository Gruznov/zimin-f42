import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N14_06703
import Zimin.F42.Z3Tree.Checks.N14_06831
import Zimin.F42.Z3Tree.Checks.N14_06959
import Zimin.F42.Z3Tree.Checks.N14_07087
import Zimin.F42.Z3Tree.Checks.N14_07215
import Zimin.F42.Z3Tree.Checks.N14_07343
import Zimin.F42.Z3Tree.Checks.N14_07471
import Zimin.F42.Z3Tree.Checks.N14_07599
import Zimin.F42.Z3Tree.Checks.N14_07727
import Zimin.F42.Z3Tree.Checks.N14_07855
import Zimin.F42.Z3Tree.Checks.N14_07983
import Zimin.F42.Z3Tree.Checks.N14_08111
import Zimin.F42.Z3Tree.Checks.N14_08239
import Zimin.F42.Z3Tree.Checks.N14_08367
import Zimin.F42.Z3Tree.Checks.N14_08495
import Zimin.F42.Z3Tree.Checks.N14_08623
import Zimin.F42.Z3Tree.Checks.N14_08751
import Zimin.F42.Z3Tree.Checks.N14_08879
import Zimin.F42.Z3Tree.Checks.N14_09007
import Zimin.F42.Z3Tree.Checks.N14_09135
import Zimin.F42.Z3Tree.Checks.N14_09263
import Zimin.F42.Z3Tree.Checks.N14_09391
import Zimin.F42.Z3Tree.Checks.N14_09519
import Zimin.F42.Z3Tree.Checks.N14_09647

/-!
# Full tree — segment `SegN14_0` (length 14): `node` on the IDs 6703 … 9774

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN14_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 6703 9775 :=
  good_trans (FullSem.good_of_checks303 6703 128 Zimin.F42.Z3Tree.Checks.N14_06703.chunk_checked : Good rows303 tails303 6703 6831) (good_trans (FullSem.good_of_checks303 6831 128 Zimin.F42.Z3Tree.Checks.N14_06831.chunk_checked : Good rows303 tails303 6831 6959) (good_trans (FullSem.good_of_checks303 6959 128 Zimin.F42.Z3Tree.Checks.N14_06959.chunk_checked : Good rows303 tails303 6959 7087) (good_trans (FullSem.good_of_checks303 7087 128 Zimin.F42.Z3Tree.Checks.N14_07087.chunk_checked : Good rows303 tails303 7087 7215) (good_trans (FullSem.good_of_checks303 7215 128 Zimin.F42.Z3Tree.Checks.N14_07215.chunk_checked : Good rows303 tails303 7215 7343) (good_trans (FullSem.good_of_checks303 7343 128 Zimin.F42.Z3Tree.Checks.N14_07343.chunk_checked : Good rows303 tails303 7343 7471) (good_trans (FullSem.good_of_checks303 7471 128 Zimin.F42.Z3Tree.Checks.N14_07471.chunk_checked : Good rows303 tails303 7471 7599) (good_trans (FullSem.good_of_checks303 7599 128 Zimin.F42.Z3Tree.Checks.N14_07599.chunk_checked : Good rows303 tails303 7599 7727) (good_trans (FullSem.good_of_checks303 7727 128 Zimin.F42.Z3Tree.Checks.N14_07727.chunk_checked : Good rows303 tails303 7727 7855) (good_trans (FullSem.good_of_checks303 7855 128 Zimin.F42.Z3Tree.Checks.N14_07855.chunk_checked : Good rows303 tails303 7855 7983) (good_trans (FullSem.good_of_checks303 7983 128 Zimin.F42.Z3Tree.Checks.N14_07983.chunk_checked : Good rows303 tails303 7983 8111) (good_trans (FullSem.good_of_checks303 8111 128 Zimin.F42.Z3Tree.Checks.N14_08111.chunk_checked : Good rows303 tails303 8111 8239) (good_trans (FullSem.good_of_checks303 8239 128 Zimin.F42.Z3Tree.Checks.N14_08239.chunk_checked : Good rows303 tails303 8239 8367) (good_trans (FullSem.good_of_checks303 8367 128 Zimin.F42.Z3Tree.Checks.N14_08367.chunk_checked : Good rows303 tails303 8367 8495) (good_trans (FullSem.good_of_checks303 8495 128 Zimin.F42.Z3Tree.Checks.N14_08495.chunk_checked : Good rows303 tails303 8495 8623) (good_trans (FullSem.good_of_checks303 8623 128 Zimin.F42.Z3Tree.Checks.N14_08623.chunk_checked : Good rows303 tails303 8623 8751) (good_trans (FullSem.good_of_checks303 8751 128 Zimin.F42.Z3Tree.Checks.N14_08751.chunk_checked : Good rows303 tails303 8751 8879) (good_trans (FullSem.good_of_checks303 8879 128 Zimin.F42.Z3Tree.Checks.N14_08879.chunk_checked : Good rows303 tails303 8879 9007) (good_trans (FullSem.good_of_checks303 9007 128 Zimin.F42.Z3Tree.Checks.N14_09007.chunk_checked : Good rows303 tails303 9007 9135) (good_trans (FullSem.good_of_checks303 9135 128 Zimin.F42.Z3Tree.Checks.N14_09135.chunk_checked : Good rows303 tails303 9135 9263) (good_trans (FullSem.good_of_checks303 9263 128 Zimin.F42.Z3Tree.Checks.N14_09263.chunk_checked : Good rows303 tails303 9263 9391) (good_trans (FullSem.good_of_checks303 9391 128 Zimin.F42.Z3Tree.Checks.N14_09391.chunk_checked : Good rows303 tails303 9391 9519) (good_trans (FullSem.good_of_checks303 9519 128 Zimin.F42.Z3Tree.Checks.N14_09519.chunk_checked : Good rows303 tails303 9519 9647) (FullSem.good_of_checks303 9647 128 Zimin.F42.Z3Tree.Checks.N14_09647.chunk_checked : Good rows303 tails303 9647 9775)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN14_0
