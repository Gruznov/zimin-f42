import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.O21_54811
import Zimin.F42.Z3Tree.Checks.O21_55067
import Zimin.F42.Z3Tree.Checks.O21_55323
import Zimin.F42.Z3Tree.Checks.O21_55579
import Zimin.F42.Z3Tree.Checks.O21_55835
import Zimin.F42.Z3Tree.Checks.O21_56091
import Zimin.F42.Z3Tree.Checks.O21_56347
import Zimin.F42.Z3Tree.Checks.O21_56603
import Zimin.F42.Z3Tree.Checks.O21_56859
import Zimin.F42.Z3Tree.Checks.O21_57115
import Zimin.F42.Z3Tree.Checks.O21_57371
import Zimin.F42.Z3Tree.Checks.O21_57627
import Zimin.F42.Z3Tree.Checks.O21_57883
import Zimin.F42.Z3Tree.Checks.O21_58139
import Zimin.F42.Z3Tree.Checks.O21_58395
import Zimin.F42.Z3Tree.Checks.O21_58651
import Zimin.F42.Z3Tree.Checks.O21_58907
import Zimin.F42.Z3Tree.Checks.O21_59163
import Zimin.F42.Z3Tree.Checks.O21_59419
import Zimin.F42.Z3Tree.Checks.O21_59675
import Zimin.F42.Z3Tree.Checks.O21_59931
import Zimin.F42.Z3Tree.Checks.O21_60187
import Zimin.F42.Z3Tree.Checks.O21_60443
import Zimin.F42.Z3Tree.Checks.O21_60699

/-!
# Full tree — segment `SegO21_0` (length 21): `ordOk3` on the IDs 54811 … 60954

The interval of 24 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO21_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 54811 60955 :=
  igood_trans (igood_of_all ordOk3 54811 256 Zimin.F42.Z3Tree.Checks.O21_54811.chunk_checked : IGood ordOk3 54811 55067) (igood_trans (igood_of_all ordOk3 55067 256 Zimin.F42.Z3Tree.Checks.O21_55067.chunk_checked : IGood ordOk3 55067 55323) (igood_trans (igood_of_all ordOk3 55323 256 Zimin.F42.Z3Tree.Checks.O21_55323.chunk_checked : IGood ordOk3 55323 55579) (igood_trans (igood_of_all ordOk3 55579 256 Zimin.F42.Z3Tree.Checks.O21_55579.chunk_checked : IGood ordOk3 55579 55835) (igood_trans (igood_of_all ordOk3 55835 256 Zimin.F42.Z3Tree.Checks.O21_55835.chunk_checked : IGood ordOk3 55835 56091) (igood_trans (igood_of_all ordOk3 56091 256 Zimin.F42.Z3Tree.Checks.O21_56091.chunk_checked : IGood ordOk3 56091 56347) (igood_trans (igood_of_all ordOk3 56347 256 Zimin.F42.Z3Tree.Checks.O21_56347.chunk_checked : IGood ordOk3 56347 56603) (igood_trans (igood_of_all ordOk3 56603 256 Zimin.F42.Z3Tree.Checks.O21_56603.chunk_checked : IGood ordOk3 56603 56859) (igood_trans (igood_of_all ordOk3 56859 256 Zimin.F42.Z3Tree.Checks.O21_56859.chunk_checked : IGood ordOk3 56859 57115) (igood_trans (igood_of_all ordOk3 57115 256 Zimin.F42.Z3Tree.Checks.O21_57115.chunk_checked : IGood ordOk3 57115 57371) (igood_trans (igood_of_all ordOk3 57371 256 Zimin.F42.Z3Tree.Checks.O21_57371.chunk_checked : IGood ordOk3 57371 57627) (igood_trans (igood_of_all ordOk3 57627 256 Zimin.F42.Z3Tree.Checks.O21_57627.chunk_checked : IGood ordOk3 57627 57883) (igood_trans (igood_of_all ordOk3 57883 256 Zimin.F42.Z3Tree.Checks.O21_57883.chunk_checked : IGood ordOk3 57883 58139) (igood_trans (igood_of_all ordOk3 58139 256 Zimin.F42.Z3Tree.Checks.O21_58139.chunk_checked : IGood ordOk3 58139 58395) (igood_trans (igood_of_all ordOk3 58395 256 Zimin.F42.Z3Tree.Checks.O21_58395.chunk_checked : IGood ordOk3 58395 58651) (igood_trans (igood_of_all ordOk3 58651 256 Zimin.F42.Z3Tree.Checks.O21_58651.chunk_checked : IGood ordOk3 58651 58907) (igood_trans (igood_of_all ordOk3 58907 256 Zimin.F42.Z3Tree.Checks.O21_58907.chunk_checked : IGood ordOk3 58907 59163) (igood_trans (igood_of_all ordOk3 59163 256 Zimin.F42.Z3Tree.Checks.O21_59163.chunk_checked : IGood ordOk3 59163 59419) (igood_trans (igood_of_all ordOk3 59419 256 Zimin.F42.Z3Tree.Checks.O21_59419.chunk_checked : IGood ordOk3 59419 59675) (igood_trans (igood_of_all ordOk3 59675 256 Zimin.F42.Z3Tree.Checks.O21_59675.chunk_checked : IGood ordOk3 59675 59931) (igood_trans (igood_of_all ordOk3 59931 256 Zimin.F42.Z3Tree.Checks.O21_59931.chunk_checked : IGood ordOk3 59931 60187) (igood_trans (igood_of_all ordOk3 60187 256 Zimin.F42.Z3Tree.Checks.O21_60187.chunk_checked : IGood ordOk3 60187 60443) (igood_trans (igood_of_all ordOk3 60443 256 Zimin.F42.Z3Tree.Checks.O21_60443.chunk_checked : IGood ordOk3 60443 60699) (igood_of_all ordOk3 60699 256 Zimin.F42.Z3Tree.Checks.O21_60699.chunk_checked : IGood ordOk3 60699 60955)))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO21_0
