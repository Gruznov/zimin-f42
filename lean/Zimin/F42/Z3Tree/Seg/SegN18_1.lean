import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.N18_31969
import Zimin.F42.Z3Tree.Checks.N18_32097
import Zimin.F42.Z3Tree.Checks.N18_32225
import Zimin.F42.Z3Tree.Checks.N18_32353
import Zimin.F42.Z3Tree.Checks.N18_32481
import Zimin.F42.Z3Tree.Checks.N18_32609
import Zimin.F42.Z3Tree.Checks.N18_32737
import Zimin.F42.Z3Tree.Checks.N18_32865
import Zimin.F42.Z3Tree.Checks.N18_32993
import Zimin.F42.Z3Tree.Checks.N18_33121
import Zimin.F42.Z3Tree.Checks.N18_33249
import Zimin.F42.Z3Tree.Checks.N18_33377
import Zimin.F42.Z3Tree.Checks.N18_33505
import Zimin.F42.Z3Tree.Checks.N18_33633
import Zimin.F42.Z3Tree.Checks.N18_33761
import Zimin.F42.Z3Tree.Checks.N18_33889
import Zimin.F42.Z3Tree.Checks.N18_34017
import Zimin.F42.Z3Tree.Checks.N18_34145
import Zimin.F42.Z3Tree.Checks.N18_34273
import Zimin.F42.Z3Tree.Checks.N18_34401
import Zimin.F42.Z3Tree.Checks.N18_34529
import Zimin.F42.Z3Tree.Checks.N18_34657
import Zimin.F42.Z3Tree.Checks.N18_34785
import Zimin.F42.Z3Tree.Checks.N18_34913

/-!
# Full tree — segment `SegN18_1` (length 18): `node` on the IDs 31969 … 35040

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN18_1
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 31969 35041 :=
  good_trans (FullSem.good_of_checks303 31969 128 Zimin.F42.Z3Tree.Checks.N18_31969.chunk_checked : Good rows303 tails303 31969 32097) (good_trans (FullSem.good_of_checks303 32097 128 Zimin.F42.Z3Tree.Checks.N18_32097.chunk_checked : Good rows303 tails303 32097 32225) (good_trans (FullSem.good_of_checks303 32225 128 Zimin.F42.Z3Tree.Checks.N18_32225.chunk_checked : Good rows303 tails303 32225 32353) (good_trans (FullSem.good_of_checks303 32353 128 Zimin.F42.Z3Tree.Checks.N18_32353.chunk_checked : Good rows303 tails303 32353 32481) (good_trans (FullSem.good_of_checks303 32481 128 Zimin.F42.Z3Tree.Checks.N18_32481.chunk_checked : Good rows303 tails303 32481 32609) (good_trans (FullSem.good_of_checks303 32609 128 Zimin.F42.Z3Tree.Checks.N18_32609.chunk_checked : Good rows303 tails303 32609 32737) (good_trans (FullSem.good_of_checks303 32737 128 Zimin.F42.Z3Tree.Checks.N18_32737.chunk_checked : Good rows303 tails303 32737 32865) (good_trans (FullSem.good_of_checks303 32865 128 Zimin.F42.Z3Tree.Checks.N18_32865.chunk_checked : Good rows303 tails303 32865 32993) (good_trans (FullSem.good_of_checks303 32993 128 Zimin.F42.Z3Tree.Checks.N18_32993.chunk_checked : Good rows303 tails303 32993 33121) (good_trans (FullSem.good_of_checks303 33121 128 Zimin.F42.Z3Tree.Checks.N18_33121.chunk_checked : Good rows303 tails303 33121 33249) (good_trans (FullSem.good_of_checks303 33249 128 Zimin.F42.Z3Tree.Checks.N18_33249.chunk_checked : Good rows303 tails303 33249 33377) (good_trans (FullSem.good_of_checks303 33377 128 Zimin.F42.Z3Tree.Checks.N18_33377.chunk_checked : Good rows303 tails303 33377 33505) (good_trans (FullSem.good_of_checks303 33505 128 Zimin.F42.Z3Tree.Checks.N18_33505.chunk_checked : Good rows303 tails303 33505 33633) (good_trans (FullSem.good_of_checks303 33633 128 Zimin.F42.Z3Tree.Checks.N18_33633.chunk_checked : Good rows303 tails303 33633 33761) (good_trans (FullSem.good_of_checks303 33761 128 Zimin.F42.Z3Tree.Checks.N18_33761.chunk_checked : Good rows303 tails303 33761 33889) (good_trans (FullSem.good_of_checks303 33889 128 Zimin.F42.Z3Tree.Checks.N18_33889.chunk_checked : Good rows303 tails303 33889 34017) (good_trans (FullSem.good_of_checks303 34017 128 Zimin.F42.Z3Tree.Checks.N18_34017.chunk_checked : Good rows303 tails303 34017 34145) (good_trans (FullSem.good_of_checks303 34145 128 Zimin.F42.Z3Tree.Checks.N18_34145.chunk_checked : Good rows303 tails303 34145 34273) (good_trans (FullSem.good_of_checks303 34273 128 Zimin.F42.Z3Tree.Checks.N18_34273.chunk_checked : Good rows303 tails303 34273 34401) (good_trans (FullSem.good_of_checks303 34401 128 Zimin.F42.Z3Tree.Checks.N18_34401.chunk_checked : Good rows303 tails303 34401 34529) (good_trans (FullSem.good_of_checks303 34529 128 Zimin.F42.Z3Tree.Checks.N18_34529.chunk_checked : Good rows303 tails303 34529 34657) (good_trans (FullSem.good_of_checks303 34657 128 Zimin.F42.Z3Tree.Checks.N18_34657.chunk_checked : Good rows303 tails303 34657 34785) (good_trans (FullSem.good_of_checks303 34785 128 Zimin.F42.Z3Tree.Checks.N18_34785.chunk_checked : Good rows303 tails303 34785 34913) (FullSem.good_of_checks303 34913 128 Zimin.F42.Z3Tree.Checks.N18_34913.chunk_checked : Good rows303 tails303 34913 35041)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN18_1
