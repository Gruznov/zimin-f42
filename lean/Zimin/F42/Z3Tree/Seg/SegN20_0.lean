import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Full.Checks.Node20
import Zimin.F42.Z3Tree.Checks.N20_46419
import Zimin.F42.Z3Tree.Checks.N20_46547
import Zimin.F42.Z3Tree.Checks.N20_46675
import Zimin.F42.Z3Tree.Checks.N20_46803
import Zimin.F42.Z3Tree.Checks.N20_46931
import Zimin.F42.Z3Tree.Checks.N20_47059
import Zimin.F42.Z3Tree.Checks.N20_47187
import Zimin.F42.Z3Tree.Checks.N20_47315
import Zimin.F42.Z3Tree.Checks.N20_47443
import Zimin.F42.Z3Tree.Checks.N20_47571
import Zimin.F42.Z3Tree.Checks.N20_47699
import Zimin.F42.Z3Tree.Checks.N20_47827
import Zimin.F42.Z3Tree.Checks.N20_47955
import Zimin.F42.Z3Tree.Checks.N20_48083
import Zimin.F42.Z3Tree.Checks.N20_48211
import Zimin.F42.Z3Tree.Checks.N20_48339
import Zimin.F42.Z3Tree.Checks.N20_48467
import Zimin.F42.Z3Tree.Checks.N20_48595
import Zimin.F42.Z3Tree.Checks.N20_48723
import Zimin.F42.Z3Tree.Checks.N20_48851
import Zimin.F42.Z3Tree.Checks.N20_48979
import Zimin.F42.Z3Tree.Checks.N20_49107
import Zimin.F42.Z3Tree.Checks.N20_49235
import Zimin.F42.Z3Tree.Checks.N20_49363

/-!
# Full tree — segment `SegN20_0` (length 20): `node` on the IDs 46291 … 49490

The interval of 24 check modules and `Node20`, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegN20_0
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : Good rows303 tails303 46291 49491 :=
  good_trans (FullSem.good_of_checks303 46291 128 Zimin.F42.Z3Full.Checks.Node20.chunk_checked : Good rows303 tails303 46291 46419) (good_trans (FullSem.good_of_checks303 46419 128 Zimin.F42.Z3Tree.Checks.N20_46419.chunk_checked : Good rows303 tails303 46419 46547) (good_trans (FullSem.good_of_checks303 46547 128 Zimin.F42.Z3Tree.Checks.N20_46547.chunk_checked : Good rows303 tails303 46547 46675) (good_trans (FullSem.good_of_checks303 46675 128 Zimin.F42.Z3Tree.Checks.N20_46675.chunk_checked : Good rows303 tails303 46675 46803) (good_trans (FullSem.good_of_checks303 46803 128 Zimin.F42.Z3Tree.Checks.N20_46803.chunk_checked : Good rows303 tails303 46803 46931) (good_trans (FullSem.good_of_checks303 46931 128 Zimin.F42.Z3Tree.Checks.N20_46931.chunk_checked : Good rows303 tails303 46931 47059) (good_trans (FullSem.good_of_checks303 47059 128 Zimin.F42.Z3Tree.Checks.N20_47059.chunk_checked : Good rows303 tails303 47059 47187) (good_trans (FullSem.good_of_checks303 47187 128 Zimin.F42.Z3Tree.Checks.N20_47187.chunk_checked : Good rows303 tails303 47187 47315) (good_trans (FullSem.good_of_checks303 47315 128 Zimin.F42.Z3Tree.Checks.N20_47315.chunk_checked : Good rows303 tails303 47315 47443) (good_trans (FullSem.good_of_checks303 47443 128 Zimin.F42.Z3Tree.Checks.N20_47443.chunk_checked : Good rows303 tails303 47443 47571) (good_trans (FullSem.good_of_checks303 47571 128 Zimin.F42.Z3Tree.Checks.N20_47571.chunk_checked : Good rows303 tails303 47571 47699) (good_trans (FullSem.good_of_checks303 47699 128 Zimin.F42.Z3Tree.Checks.N20_47699.chunk_checked : Good rows303 tails303 47699 47827) (good_trans (FullSem.good_of_checks303 47827 128 Zimin.F42.Z3Tree.Checks.N20_47827.chunk_checked : Good rows303 tails303 47827 47955) (good_trans (FullSem.good_of_checks303 47955 128 Zimin.F42.Z3Tree.Checks.N20_47955.chunk_checked : Good rows303 tails303 47955 48083) (good_trans (FullSem.good_of_checks303 48083 128 Zimin.F42.Z3Tree.Checks.N20_48083.chunk_checked : Good rows303 tails303 48083 48211) (good_trans (FullSem.good_of_checks303 48211 128 Zimin.F42.Z3Tree.Checks.N20_48211.chunk_checked : Good rows303 tails303 48211 48339) (good_trans (FullSem.good_of_checks303 48339 128 Zimin.F42.Z3Tree.Checks.N20_48339.chunk_checked : Good rows303 tails303 48339 48467) (good_trans (FullSem.good_of_checks303 48467 128 Zimin.F42.Z3Tree.Checks.N20_48467.chunk_checked : Good rows303 tails303 48467 48595) (good_trans (FullSem.good_of_checks303 48595 128 Zimin.F42.Z3Tree.Checks.N20_48595.chunk_checked : Good rows303 tails303 48595 48723) (good_trans (FullSem.good_of_checks303 48723 128 Zimin.F42.Z3Tree.Checks.N20_48723.chunk_checked : Good rows303 tails303 48723 48851) (good_trans (FullSem.good_of_checks303 48851 128 Zimin.F42.Z3Tree.Checks.N20_48851.chunk_checked : Good rows303 tails303 48851 48979) (good_trans (FullSem.good_of_checks303 48979 128 Zimin.F42.Z3Tree.Checks.N20_48979.chunk_checked : Good rows303 tails303 48979 49107) (good_trans (FullSem.good_of_checks303 49107 128 Zimin.F42.Z3Tree.Checks.N20_49107.chunk_checked : Good rows303 tails303 49107 49235) (good_trans (FullSem.good_of_checks303 49235 128 Zimin.F42.Z3Tree.Checks.N20_49235.chunk_checked : Good rows303 tails303 49235 49363) (FullSem.good_of_checks303 49363 128 Zimin.F42.Z3Tree.Checks.N20_49363.chunk_checked : Good rows303 tails303 49363 49491))))))))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegN20_0
