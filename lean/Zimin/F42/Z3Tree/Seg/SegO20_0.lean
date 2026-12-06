import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Order20
import Zimin.F42.Z3Tree.Checks.O20_46547
import Zimin.F42.Z3Tree.Checks.O20_46803
import Zimin.F42.Z3Tree.Checks.O20_47059
import Zimin.F42.Z3Tree.Checks.O20_47315
import Zimin.F42.Z3Tree.Checks.O20_47571
import Zimin.F42.Z3Tree.Checks.O20_47827
import Zimin.F42.Z3Tree.Checks.O20_48083
import Zimin.F42.Z3Tree.Checks.O20_48339
import Zimin.F42.Z3Tree.Checks.O20_48595
import Zimin.F42.Z3Tree.Checks.O20_48851
import Zimin.F42.Z3Tree.Checks.O20_49107
import Zimin.F42.Z3Tree.Checks.O20_49363
import Zimin.F42.Z3Tree.Checks.O20_49619
import Zimin.F42.Z3Tree.Checks.O20_49875
import Zimin.F42.Z3Tree.Checks.O20_50131
import Zimin.F42.Z3Tree.Checks.O20_50387
import Zimin.F42.Z3Tree.Checks.O20_50643
import Zimin.F42.Z3Tree.Checks.O20_50899
import Zimin.F42.Z3Tree.Checks.O20_51155
import Zimin.F42.Z3Tree.Checks.O20_51411
import Zimin.F42.Z3Tree.Checks.O20_51667
import Zimin.F42.Z3Tree.Checks.O20_51923
import Zimin.F42.Z3Tree.Checks.O20_52179
import Zimin.F42.Z3Tree.Checks.O20_52435

/-!
# Full tree — segment `SegO20_0` (length 20): `ordOk3` on the IDs 46291 … 52690

The interval of 24 check modules and `Order20`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO20_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 46291 52691 :=
  igood_trans (igood_of_all ordOk3 46291 256 Zimin.F42.Z3Full.Checks.Order20.chunk_checked : IGood ordOk3 46291 46547) (igood_trans (igood_of_all ordOk3 46547 256 Zimin.F42.Z3Tree.Checks.O20_46547.chunk_checked : IGood ordOk3 46547 46803) (igood_trans (igood_of_all ordOk3 46803 256 Zimin.F42.Z3Tree.Checks.O20_46803.chunk_checked : IGood ordOk3 46803 47059) (igood_trans (igood_of_all ordOk3 47059 256 Zimin.F42.Z3Tree.Checks.O20_47059.chunk_checked : IGood ordOk3 47059 47315) (igood_trans (igood_of_all ordOk3 47315 256 Zimin.F42.Z3Tree.Checks.O20_47315.chunk_checked : IGood ordOk3 47315 47571) (igood_trans (igood_of_all ordOk3 47571 256 Zimin.F42.Z3Tree.Checks.O20_47571.chunk_checked : IGood ordOk3 47571 47827) (igood_trans (igood_of_all ordOk3 47827 256 Zimin.F42.Z3Tree.Checks.O20_47827.chunk_checked : IGood ordOk3 47827 48083) (igood_trans (igood_of_all ordOk3 48083 256 Zimin.F42.Z3Tree.Checks.O20_48083.chunk_checked : IGood ordOk3 48083 48339) (igood_trans (igood_of_all ordOk3 48339 256 Zimin.F42.Z3Tree.Checks.O20_48339.chunk_checked : IGood ordOk3 48339 48595) (igood_trans (igood_of_all ordOk3 48595 256 Zimin.F42.Z3Tree.Checks.O20_48595.chunk_checked : IGood ordOk3 48595 48851) (igood_trans (igood_of_all ordOk3 48851 256 Zimin.F42.Z3Tree.Checks.O20_48851.chunk_checked : IGood ordOk3 48851 49107) (igood_trans (igood_of_all ordOk3 49107 256 Zimin.F42.Z3Tree.Checks.O20_49107.chunk_checked : IGood ordOk3 49107 49363) (igood_trans (igood_of_all ordOk3 49363 256 Zimin.F42.Z3Tree.Checks.O20_49363.chunk_checked : IGood ordOk3 49363 49619) (igood_trans (igood_of_all ordOk3 49619 256 Zimin.F42.Z3Tree.Checks.O20_49619.chunk_checked : IGood ordOk3 49619 49875) (igood_trans (igood_of_all ordOk3 49875 256 Zimin.F42.Z3Tree.Checks.O20_49875.chunk_checked : IGood ordOk3 49875 50131) (igood_trans (igood_of_all ordOk3 50131 256 Zimin.F42.Z3Tree.Checks.O20_50131.chunk_checked : IGood ordOk3 50131 50387) (igood_trans (igood_of_all ordOk3 50387 256 Zimin.F42.Z3Tree.Checks.O20_50387.chunk_checked : IGood ordOk3 50387 50643) (igood_trans (igood_of_all ordOk3 50643 256 Zimin.F42.Z3Tree.Checks.O20_50643.chunk_checked : IGood ordOk3 50643 50899) (igood_trans (igood_of_all ordOk3 50899 256 Zimin.F42.Z3Tree.Checks.O20_50899.chunk_checked : IGood ordOk3 50899 51155) (igood_trans (igood_of_all ordOk3 51155 256 Zimin.F42.Z3Tree.Checks.O20_51155.chunk_checked : IGood ordOk3 51155 51411) (igood_trans (igood_of_all ordOk3 51411 256 Zimin.F42.Z3Tree.Checks.O20_51411.chunk_checked : IGood ordOk3 51411 51667) (igood_trans (igood_of_all ordOk3 51667 256 Zimin.F42.Z3Tree.Checks.O20_51667.chunk_checked : IGood ordOk3 51667 51923) (igood_trans (igood_of_all ordOk3 51923 256 Zimin.F42.Z3Tree.Checks.O20_51923.chunk_checked : IGood ordOk3 51923 52179) (igood_trans (igood_of_all ordOk3 52179 256 Zimin.F42.Z3Tree.Checks.O20_52179.chunk_checked : IGood ordOk3 52179 52435) (igood_of_all ordOk3 52435 256 Zimin.F42.Z3Tree.Checks.O20_52435.chunk_checked : IGood ordOk3 52435 52691))))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO20_0
