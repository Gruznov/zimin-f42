import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O13_04218
import Zimin.F42.Z3Tree.Checks.O13_04474
import Zimin.F42.Z3Tree.Checks.O13_04730
import Zimin.F42.Z3Tree.Checks.O13_04986
import Zimin.F42.Z3Tree.Checks.O13_05242
import Zimin.F42.Z3Tree.Checks.O13_05498
import Zimin.F42.Z3Tree.Checks.O13_05754
import Zimin.F42.Z3Tree.Checks.O13_06010
import Zimin.F42.Z3Tree.Checks.O13_06266
import Zimin.F42.Z3Tree.Checks.O13_06522

/-!
# Full tree — segment `SegO13_0` (length 13): `ordOk3` on the IDs 4218 … 6702

The interval of 10 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO13_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 4218 6703 :=
  igood_trans (igood_of_all ordOk3 4218 256 Zimin.F42.Z3Tree.Checks.O13_04218.chunk_checked : IGood ordOk3 4218 4474) (igood_trans (igood_of_all ordOk3 4474 256 Zimin.F42.Z3Tree.Checks.O13_04474.chunk_checked : IGood ordOk3 4474 4730) (igood_trans (igood_of_all ordOk3 4730 256 Zimin.F42.Z3Tree.Checks.O13_04730.chunk_checked : IGood ordOk3 4730 4986) (igood_trans (igood_of_all ordOk3 4986 256 Zimin.F42.Z3Tree.Checks.O13_04986.chunk_checked : IGood ordOk3 4986 5242) (igood_trans (igood_of_all ordOk3 5242 256 Zimin.F42.Z3Tree.Checks.O13_05242.chunk_checked : IGood ordOk3 5242 5498) (igood_trans (igood_of_all ordOk3 5498 256 Zimin.F42.Z3Tree.Checks.O13_05498.chunk_checked : IGood ordOk3 5498 5754) (igood_trans (igood_of_all ordOk3 5754 256 Zimin.F42.Z3Tree.Checks.O13_05754.chunk_checked : IGood ordOk3 5754 6010) (igood_trans (igood_of_all ordOk3 6010 256 Zimin.F42.Z3Tree.Checks.O13_06010.chunk_checked : IGood ordOk3 6010 6266) (igood_trans (igood_of_all ordOk3 6266 256 Zimin.F42.Z3Tree.Checks.O13_06266.chunk_checked : IGood ordOk3 6266 6522) (igood_of_all ordOk3 6522 181 Zimin.F42.Z3Tree.Checks.O13_06522.chunk_checked : IGood ordOk3 6522 6703)))))))))
end Zimin.F42.Z3Tree.Seg.SegO13_0
