import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B22_63811
import Zimin.F42.Z3Tree.Checks.B22_63875
import Zimin.F42.Z3Tree.Checks.B22_63939
import Zimin.F42.Z3Tree.Checks.B22_64003
import Zimin.F42.Z3Tree.Checks.B22_64067
import Zimin.F42.Z3Tree.Checks.B22_64131
import Zimin.F42.Z3Tree.Checks.B22_64195
import Zimin.F42.Z3Tree.Checks.B22_64259
import Zimin.F42.Z3Tree.Checks.B22_64323
import Zimin.F42.Z3Tree.Checks.B22_64387
import Zimin.F42.Z3Tree.Checks.B22_64451
import Zimin.F42.Z3Tree.Checks.B22_64515
import Zimin.F42.Z3Tree.Checks.B22_64579
import Zimin.F42.Z3Tree.Checks.B22_64643
import Zimin.F42.Z3Tree.Checks.B22_64707
import Zimin.F42.Z3Tree.Checks.B22_64771
import Zimin.F42.Z3Tree.Checks.B22_64835
import Zimin.F42.Z3Tree.Checks.B22_64899
import Zimin.F42.Z3Tree.Checks.B22_64963
import Zimin.F42.Z3Tree.Checks.B22_65027
import Zimin.F42.Z3Tree.Checks.B22_65091
import Zimin.F42.Z3Tree.Checks.B22_65155
import Zimin.F42.Z3Tree.Checks.B22_65219
import Zimin.F42.Z3Tree.Checks.B22_65283

/-!
# Boundary and dictionary — G.SegB23_1: the check (C) and the pairs of the group SegB23_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 63811 … 65346, 1972 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB23_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B22_63811 : (List.range' 63811 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63811.desc k)) = true := by decide +kernel
theorem cuts_B22_63875 : (List.range' 63875 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63875.desc k)) = true := by decide +kernel
theorem cuts_B22_63939 : (List.range' 63939 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63939.desc k)) = true := by decide +kernel
theorem cuts_B22_64003 : (List.range' 64003 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64003.desc k)) = true := by decide +kernel
theorem cuts_B22_64067 : (List.range' 64067 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64067.desc k)) = true := by decide +kernel
theorem cuts_B22_64131 : (List.range' 64131 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64131.desc k)) = true := by decide +kernel
theorem cuts_B22_64195 : (List.range' 64195 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64195.desc k)) = true := by decide +kernel
theorem cuts_B22_64259 : (List.range' 64259 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64259.desc k)) = true := by decide +kernel
theorem cuts_B22_64323 : (List.range' 64323 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64323.desc k)) = true := by decide +kernel
theorem cuts_B22_64387 : (List.range' 64387 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64387.desc k)) = true := by decide +kernel
theorem cuts_B22_64451 : (List.range' 64451 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64451.desc k)) = true := by decide +kernel
theorem cuts_B22_64515 : (List.range' 64515 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64515.desc k)) = true := by decide +kernel
theorem cuts_B22_64579 : (List.range' 64579 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64579.desc k)) = true := by decide +kernel
theorem cuts_B22_64643 : (List.range' 64643 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64643.desc k)) = true := by decide +kernel
theorem cuts_B22_64707 : (List.range' 64707 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64707.desc k)) = true := by decide +kernel
theorem cuts_B22_64771 : (List.range' 64771 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64771.desc k)) = true := by decide +kernel
theorem cuts_B22_64835 : (List.range' 64835 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64835.desc k)) = true := by decide +kernel
theorem cuts_B22_64899 : (List.range' 64899 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64899.desc k)) = true := by decide +kernel
theorem cuts_B22_64963 : (List.range' 64963 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_64963.desc k)) = true := by decide +kernel
theorem cuts_B22_65027 : (List.range' 65027 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65027.desc k)) = true := by decide +kernel
theorem cuts_B22_65091 : (List.range' 65091 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65091.desc k)) = true := by decide +kernel
theorem cuts_B22_65155 : (List.range' 65155 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65155.desc k)) = true := by decide +kernel
theorem cuts_B22_65219 : (List.range' 65219 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65219.desc k)) = true := by decide +kernel
theorem cuts_B22_65283 : (List.range' 65283 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65283.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B22_63811.desc 63811 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63875.desc 63875 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63939.desc 63939 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64003.desc 64003 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64067.desc 64067 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64131.desc 64131 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64195.desc 64195 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64259.desc 64259 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64323.desc 64323 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64387.desc 64387 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64451.desc 64451 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64515.desc 64515 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64579.desc 64579 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64643.desc 64643 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64707.desc 64707 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64771.desc 64771 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64835.desc 64835 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64899.desc 64899 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_64963.desc 64963 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65027.desc 65027 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65091.desc 65091 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65155.desc 65155 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65219.desc 65219 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65283.desc 65283 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 63811 65347 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63811.desc 72391 63811 64 Z3Tree.Checks.B22_63811.chunk_checked hfree) (csem_of_cuts cuts_B22_63811))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63875.desc 72391 63875 64 Z3Tree.Checks.B22_63875.chunk_checked hfree) (csem_of_cuts cuts_B22_63875))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63939.desc 72391 63939 64 Z3Tree.Checks.B22_63939.chunk_checked hfree) (csem_of_cuts cuts_B22_63939))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64003.desc 72391 64003 64 Z3Tree.Checks.B22_64003.chunk_checked hfree) (csem_of_cuts cuts_B22_64003))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64067.desc 72391 64067 64 Z3Tree.Checks.B22_64067.chunk_checked hfree) (csem_of_cuts cuts_B22_64067))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64131.desc 72391 64131 64 Z3Tree.Checks.B22_64131.chunk_checked hfree) (csem_of_cuts cuts_B22_64131))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64195.desc 72391 64195 64 Z3Tree.Checks.B22_64195.chunk_checked hfree) (csem_of_cuts cuts_B22_64195))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64259.desc 72391 64259 64 Z3Tree.Checks.B22_64259.chunk_checked hfree) (csem_of_cuts cuts_B22_64259))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64323.desc 72391 64323 64 Z3Tree.Checks.B22_64323.chunk_checked hfree) (csem_of_cuts cuts_B22_64323))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64387.desc 72391 64387 64 Z3Tree.Checks.B22_64387.chunk_checked hfree) (csem_of_cuts cuts_B22_64387))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64451.desc 72391 64451 64 Z3Tree.Checks.B22_64451.chunk_checked hfree) (csem_of_cuts cuts_B22_64451))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64515.desc 72391 64515 64 Z3Tree.Checks.B22_64515.chunk_checked hfree) (csem_of_cuts cuts_B22_64515))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64579.desc 72391 64579 64 Z3Tree.Checks.B22_64579.chunk_checked hfree) (csem_of_cuts cuts_B22_64579))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64643.desc 72391 64643 64 Z3Tree.Checks.B22_64643.chunk_checked hfree) (csem_of_cuts cuts_B22_64643))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64707.desc 72391 64707 64 Z3Tree.Checks.B22_64707.chunk_checked hfree) (csem_of_cuts cuts_B22_64707))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64771.desc 72391 64771 64 Z3Tree.Checks.B22_64771.chunk_checked hfree) (csem_of_cuts cuts_B22_64771))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64835.desc 72391 64835 64 Z3Tree.Checks.B22_64835.chunk_checked hfree) (csem_of_cuts cuts_B22_64835))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64899.desc 72391 64899 64 Z3Tree.Checks.B22_64899.chunk_checked hfree) (csem_of_cuts cuts_B22_64899))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_64963.desc 72391 64963 64 Z3Tree.Checks.B22_64963.chunk_checked hfree) (csem_of_cuts cuts_B22_64963))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65027.desc 72391 65027 64 Z3Tree.Checks.B22_65027.chunk_checked hfree) (csem_of_cuts cuts_B22_65027))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65091.desc 72391 65091 64 Z3Tree.Checks.B22_65091.chunk_checked hfree) (csem_of_cuts cuts_B22_65091))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65155.desc 72391 65155 64 Z3Tree.Checks.B22_65155.chunk_checked hfree) (csem_of_cuts cuts_B22_65155))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65219.desc 72391 65219 64 Z3Tree.Checks.B22_65219.chunk_checked hfree) (csem_of_cuts cuts_B22_65219))
    (bsem_mk (psem_of_all Z3Tree.Checks.B22_65283.desc 72391 65283 64 Z3Tree.Checks.B22_65283.chunk_checked hfree) (csem_of_cuts cuts_B22_65283))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB23_1
