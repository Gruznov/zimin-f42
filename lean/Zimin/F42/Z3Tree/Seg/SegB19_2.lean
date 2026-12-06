import Zimin.F42.Z3Tree.SemFull
import Zimin.F42.Z3Tree.Checks.B18_35041
import Zimin.F42.Z3Tree.Checks.B18_35169
import Zimin.F42.Z3Tree.Checks.B18_35297
import Zimin.F42.Z3Tree.Checks.B18_35425
import Zimin.F42.Z3Tree.Checks.B18_35553
import Zimin.F42.Z3Tree.Checks.B18_35681
import Zimin.F42.Z3Tree.Checks.B18_35809
import Zimin.F42.Z3Tree.Checks.B18_35937
import Zimin.F42.Z3Tree.Checks.B18_36065
import Zimin.F42.Z3Tree.Checks.B18_36193
import Zimin.F42.Z3Tree.Checks.B18_36321
import Zimin.F42.Z3Tree.Checks.B18_36449
import Zimin.F42.Z3Tree.Checks.B18_36577
import Zimin.F42.Z3Tree.Checks.B18_36705
import Zimin.F42.Z3Tree.Checks.B18_36833
import Zimin.F42.Z3Tree.Checks.B18_36961
import Zimin.F42.Z3Tree.Checks.B18_37089
import Zimin.F42.Z3Tree.Checks.B18_37217
import Zimin.F42.Z3Tree.Checks.B18_37345

/-!
# Full tree — segment `SegB19_2` (length 19): the checked branches of the parents 35041 … 37410, live children below 46291

The interval of 19 check modules, glued in order.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.Seg.SegB19_2
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull
theorem seg : ISem 46291 35041 37411 :=
  isem_trans (Zimin.F42.Z3Tree.Checks.B18_35041.chunk_sem : ISem 46291 35041 35169) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_35169.chunk_sem : ISem 46291 35169 35297) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_35297.chunk_sem : ISem 46291 35297 35425) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_35425.chunk_sem : ISem 46291 35425 35553) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_35553.chunk_sem : ISem 46291 35553 35681) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_35681.chunk_sem : ISem 46291 35681 35809) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_35809.chunk_sem : ISem 46291 35809 35937) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_35937.chunk_sem : ISem 46291 35937 36065) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36065.chunk_sem : ISem 46291 36065 36193) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36193.chunk_sem : ISem 46291 36193 36321) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36321.chunk_sem : ISem 46291 36321 36449) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36449.chunk_sem : ISem 46291 36449 36577) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36577.chunk_sem : ISem 46291 36577 36705) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36705.chunk_sem : ISem 46291 36705 36833) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36833.chunk_sem : ISem 46291 36833 36961) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_36961.chunk_sem : ISem 46291 36961 37089) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_37089.chunk_sem : ISem 46291 37089 37217) (isem_trans (Zimin.F42.Z3Tree.Checks.B18_37217.chunk_sem : ISem 46291 37217 37345) (Zimin.F42.Z3Tree.Checks.B18_37345.chunk_sem : ISem 46291 37345 37411))))))))))))))))))
end Zimin.F42.Z3Tree.Seg.SegB19_2
