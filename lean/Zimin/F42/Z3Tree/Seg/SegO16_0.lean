import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Order16
import Zimin.F42.Z3Tree.Checks.O16_15371
import Zimin.F42.Z3Tree.Checks.O16_15627
import Zimin.F42.Z3Tree.Checks.O16_15883
import Zimin.F42.Z3Tree.Checks.O16_16139
import Zimin.F42.Z3Tree.Checks.O16_16395
import Zimin.F42.Z3Tree.Checks.O16_16651
import Zimin.F42.Z3Tree.Checks.O16_16907
import Zimin.F42.Z3Tree.Checks.O16_17163
import Zimin.F42.Z3Tree.Checks.O16_17419
import Zimin.F42.Z3Tree.Checks.O16_17675
import Zimin.F42.Z3Tree.Checks.O16_17931
import Zimin.F42.Z3Tree.Checks.O16_18187
import Zimin.F42.Z3Tree.Checks.O16_18443
import Zimin.F42.Z3Tree.Checks.O16_18699
import Zimin.F42.Z3Tree.Checks.O16_18955
import Zimin.F42.Z3Tree.Checks.O16_19211
import Zimin.F42.Z3Tree.Checks.O16_19467
import Zimin.F42.Z3Tree.Checks.O16_19723
import Zimin.F42.Z3Tree.Checks.O16_19979
import Zimin.F42.Z3Tree.Checks.O16_20235
import Zimin.F42.Z3Tree.Checks.O16_20491
import Zimin.F42.Z3Tree.Checks.O16_20747
import Zimin.F42.Z3Tree.Checks.O16_21003
import Zimin.F42.Z3Tree.Checks.O16_21259

/-!
# Full tree — segment `SegO16_0` (length 16): `ordOk3` on the IDs 15115 … 21352

The interval of 24 check modules and `Order16`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegO16_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : IGood ordOk3 15115 21353 :=
  igood_trans (igood_of_all ordOk3 15115 256 Zimin.F42.Z3Full.Checks.Order16.chunk_checked : IGood ordOk3 15115 15371) (igood_trans (igood_of_all ordOk3 15371 256 Zimin.F42.Z3Tree.Checks.O16_15371.chunk_checked : IGood ordOk3 15371 15627) (igood_trans (igood_of_all ordOk3 15627 256 Zimin.F42.Z3Tree.Checks.O16_15627.chunk_checked : IGood ordOk3 15627 15883) (igood_trans (igood_of_all ordOk3 15883 256 Zimin.F42.Z3Tree.Checks.O16_15883.chunk_checked : IGood ordOk3 15883 16139) (igood_trans (igood_of_all ordOk3 16139 256 Zimin.F42.Z3Tree.Checks.O16_16139.chunk_checked : IGood ordOk3 16139 16395) (igood_trans (igood_of_all ordOk3 16395 256 Zimin.F42.Z3Tree.Checks.O16_16395.chunk_checked : IGood ordOk3 16395 16651) (igood_trans (igood_of_all ordOk3 16651 256 Zimin.F42.Z3Tree.Checks.O16_16651.chunk_checked : IGood ordOk3 16651 16907) (igood_trans (igood_of_all ordOk3 16907 256 Zimin.F42.Z3Tree.Checks.O16_16907.chunk_checked : IGood ordOk3 16907 17163) (igood_trans (igood_of_all ordOk3 17163 256 Zimin.F42.Z3Tree.Checks.O16_17163.chunk_checked : IGood ordOk3 17163 17419) (igood_trans (igood_of_all ordOk3 17419 256 Zimin.F42.Z3Tree.Checks.O16_17419.chunk_checked : IGood ordOk3 17419 17675) (igood_trans (igood_of_all ordOk3 17675 256 Zimin.F42.Z3Tree.Checks.O16_17675.chunk_checked : IGood ordOk3 17675 17931) (igood_trans (igood_of_all ordOk3 17931 256 Zimin.F42.Z3Tree.Checks.O16_17931.chunk_checked : IGood ordOk3 17931 18187) (igood_trans (igood_of_all ordOk3 18187 256 Zimin.F42.Z3Tree.Checks.O16_18187.chunk_checked : IGood ordOk3 18187 18443) (igood_trans (igood_of_all ordOk3 18443 256 Zimin.F42.Z3Tree.Checks.O16_18443.chunk_checked : IGood ordOk3 18443 18699) (igood_trans (igood_of_all ordOk3 18699 256 Zimin.F42.Z3Tree.Checks.O16_18699.chunk_checked : IGood ordOk3 18699 18955) (igood_trans (igood_of_all ordOk3 18955 256 Zimin.F42.Z3Tree.Checks.O16_18955.chunk_checked : IGood ordOk3 18955 19211) (igood_trans (igood_of_all ordOk3 19211 256 Zimin.F42.Z3Tree.Checks.O16_19211.chunk_checked : IGood ordOk3 19211 19467) (igood_trans (igood_of_all ordOk3 19467 256 Zimin.F42.Z3Tree.Checks.O16_19467.chunk_checked : IGood ordOk3 19467 19723) (igood_trans (igood_of_all ordOk3 19723 256 Zimin.F42.Z3Tree.Checks.O16_19723.chunk_checked : IGood ordOk3 19723 19979) (igood_trans (igood_of_all ordOk3 19979 256 Zimin.F42.Z3Tree.Checks.O16_19979.chunk_checked : IGood ordOk3 19979 20235) (igood_trans (igood_of_all ordOk3 20235 256 Zimin.F42.Z3Tree.Checks.O16_20235.chunk_checked : IGood ordOk3 20235 20491) (igood_trans (igood_of_all ordOk3 20491 256 Zimin.F42.Z3Tree.Checks.O16_20491.chunk_checked : IGood ordOk3 20491 20747) (igood_trans (igood_of_all ordOk3 20747 256 Zimin.F42.Z3Tree.Checks.O16_20747.chunk_checked : IGood ordOk3 20747 21003) (igood_trans (igood_of_all ordOk3 21003 256 Zimin.F42.Z3Tree.Checks.O16_21003.chunk_checked : IGood ordOk3 21003 21259) (igood_of_all ordOk3 21259 94 Zimin.F42.Z3Tree.Checks.O16_21259.chunk_checked : IGood ordOk3 21259 21353))))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegO16_0
