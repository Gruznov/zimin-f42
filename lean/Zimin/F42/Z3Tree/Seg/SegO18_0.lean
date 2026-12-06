import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O18_28897
import Zimin.F42.Z3Tree.Checks.O18_29153
import Zimin.F42.Z3Tree.Checks.O18_29409
import Zimin.F42.Z3Tree.Checks.O18_29665
import Zimin.F42.Z3Tree.Checks.O18_29921
import Zimin.F42.Z3Tree.Checks.O18_30177
import Zimin.F42.Z3Tree.Checks.O18_30433
import Zimin.F42.Z3Tree.Checks.O18_30689
import Zimin.F42.Z3Tree.Checks.O18_30945
import Zimin.F42.Z3Tree.Checks.O18_31201
import Zimin.F42.Z3Tree.Checks.O18_31457
import Zimin.F42.Z3Tree.Checks.O18_31713
import Zimin.F42.Z3Tree.Checks.O18_31969
import Zimin.F42.Z3Tree.Checks.O18_32225
import Zimin.F42.Z3Tree.Checks.O18_32481
import Zimin.F42.Z3Tree.Checks.O18_32737
import Zimin.F42.Z3Tree.Checks.O18_32993
import Zimin.F42.Z3Tree.Checks.O18_33249
import Zimin.F42.Z3Tree.Checks.O18_33505
import Zimin.F42.Z3Tree.Checks.O18_33761
import Zimin.F42.Z3Tree.Checks.O18_34017
import Zimin.F42.Z3Tree.Checks.O18_34273
import Zimin.F42.Z3Tree.Checks.O18_34529
import Zimin.F42.Z3Tree.Checks.O18_34785

/-!
# Full tree — segment `SegO18_0` (length 18): `ordOk3` on the IDs 28897 … 35040

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO18_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 28897 35041 :=
  igood_trans (igood_of_all ordOk3 28897 256 Zimin.F42.Z3Tree.Checks.O18_28897.chunk_checked : IGood ordOk3 28897 29153) (igood_trans (igood_of_all ordOk3 29153 256 Zimin.F42.Z3Tree.Checks.O18_29153.chunk_checked : IGood ordOk3 29153 29409) (igood_trans (igood_of_all ordOk3 29409 256 Zimin.F42.Z3Tree.Checks.O18_29409.chunk_checked : IGood ordOk3 29409 29665) (igood_trans (igood_of_all ordOk3 29665 256 Zimin.F42.Z3Tree.Checks.O18_29665.chunk_checked : IGood ordOk3 29665 29921) (igood_trans (igood_of_all ordOk3 29921 256 Zimin.F42.Z3Tree.Checks.O18_29921.chunk_checked : IGood ordOk3 29921 30177) (igood_trans (igood_of_all ordOk3 30177 256 Zimin.F42.Z3Tree.Checks.O18_30177.chunk_checked : IGood ordOk3 30177 30433) (igood_trans (igood_of_all ordOk3 30433 256 Zimin.F42.Z3Tree.Checks.O18_30433.chunk_checked : IGood ordOk3 30433 30689) (igood_trans (igood_of_all ordOk3 30689 256 Zimin.F42.Z3Tree.Checks.O18_30689.chunk_checked : IGood ordOk3 30689 30945) (igood_trans (igood_of_all ordOk3 30945 256 Zimin.F42.Z3Tree.Checks.O18_30945.chunk_checked : IGood ordOk3 30945 31201) (igood_trans (igood_of_all ordOk3 31201 256 Zimin.F42.Z3Tree.Checks.O18_31201.chunk_checked : IGood ordOk3 31201 31457) (igood_trans (igood_of_all ordOk3 31457 256 Zimin.F42.Z3Tree.Checks.O18_31457.chunk_checked : IGood ordOk3 31457 31713) (igood_trans (igood_of_all ordOk3 31713 256 Zimin.F42.Z3Tree.Checks.O18_31713.chunk_checked : IGood ordOk3 31713 31969) (igood_trans (igood_of_all ordOk3 31969 256 Zimin.F42.Z3Tree.Checks.O18_31969.chunk_checked : IGood ordOk3 31969 32225) (igood_trans (igood_of_all ordOk3 32225 256 Zimin.F42.Z3Tree.Checks.O18_32225.chunk_checked : IGood ordOk3 32225 32481) (igood_trans (igood_of_all ordOk3 32481 256 Zimin.F42.Z3Tree.Checks.O18_32481.chunk_checked : IGood ordOk3 32481 32737) (igood_trans (igood_of_all ordOk3 32737 256 Zimin.F42.Z3Tree.Checks.O18_32737.chunk_checked : IGood ordOk3 32737 32993) (igood_trans (igood_of_all ordOk3 32993 256 Zimin.F42.Z3Tree.Checks.O18_32993.chunk_checked : IGood ordOk3 32993 33249) (igood_trans (igood_of_all ordOk3 33249 256 Zimin.F42.Z3Tree.Checks.O18_33249.chunk_checked : IGood ordOk3 33249 33505) (igood_trans (igood_of_all ordOk3 33505 256 Zimin.F42.Z3Tree.Checks.O18_33505.chunk_checked : IGood ordOk3 33505 33761) (igood_trans (igood_of_all ordOk3 33761 256 Zimin.F42.Z3Tree.Checks.O18_33761.chunk_checked : IGood ordOk3 33761 34017) (igood_trans (igood_of_all ordOk3 34017 256 Zimin.F42.Z3Tree.Checks.O18_34017.chunk_checked : IGood ordOk3 34017 34273) (igood_trans (igood_of_all ordOk3 34273 256 Zimin.F42.Z3Tree.Checks.O18_34273.chunk_checked : IGood ordOk3 34273 34529) (igood_trans (igood_of_all ordOk3 34529 256 Zimin.F42.Z3Tree.Checks.O18_34529.chunk_checked : IGood ordOk3 34529 34785) (igood_of_all ordOk3 34785 256 Zimin.F42.Z3Tree.Checks.O18_34785.chunk_checked : IGood ordOk3 34785 35041)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO18_0
