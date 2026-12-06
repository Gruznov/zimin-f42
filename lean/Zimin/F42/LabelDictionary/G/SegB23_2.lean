import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B22_65347
import Zimin.F42.Z3Tree.Checks.B22_65411
import Zimin.F42.Z3Tree.Checks.B22_65475
import Zimin.F42.Z3Tree.Checks.B22_65539
import Zimin.F42.Z3Tree.Checks.B22_65603
import Zimin.F42.Z3Tree.Checks.B22_65667
import Zimin.F42.Z3Tree.Checks.B22_65731
import Zimin.F42.Z3Tree.Checks.B22_65795
import Zimin.F42.Z3Tree.Checks.B22_65859
import Zimin.F42.Z3Tree.Checks.B22_65923
import Zimin.F42.Z3Tree.Checks.B22_65987
import Zimin.F42.Z3Tree.Checks.B22_66051
import Zimin.F42.Z3Tree.Checks.B22_66115
import Zimin.F42.Z3Tree.Checks.B22_66179
import Zimin.F42.Z3Tree.Checks.B22_66243
import Zimin.F42.Z3Tree.Checks.B22_66307
import Zimin.F42.Z3Tree.Checks.B22_66371
import Zimin.F42.Z3Tree.Checks.B22_66435
import Zimin.F42.Z3Tree.Checks.B22_66499
import Zimin.F42.Z3Tree.Checks.B22_66563
import Zimin.F42.Z3Tree.Checks.B22_66627
import Zimin.F42.Z3Tree.Checks.B22_66691
import Zimin.F42.Z3Tree.Checks.B22_66755
import Zimin.F42.Z3Tree.Checks.B22_66819

/-!
# Boundary and dictionary — G.SegB23_2: the check (C) and the pairs of the group SegB23_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 65347 … 66882, 1981 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB23_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B22_65347 : (List.range' 65347 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65347.desc k)) = true := by decide +kernel
theorem cuts_B22_65411 : (List.range' 65411 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65411.desc k)) = true := by decide +kernel
theorem cuts_B22_65475 : (List.range' 65475 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65475.desc k)) = true := by decide +kernel
theorem cuts_B22_65539 : (List.range' 65539 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65539.desc k)) = true := by decide +kernel
theorem cuts_B22_65603 : (List.range' 65603 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65603.desc k)) = true := by decide +kernel
theorem cuts_B22_65667 : (List.range' 65667 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65667.desc k)) = true := by decide +kernel
theorem cuts_B22_65731 : (List.range' 65731 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65731.desc k)) = true := by decide +kernel
theorem cuts_B22_65795 : (List.range' 65795 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65795.desc k)) = true := by decide +kernel
theorem cuts_B22_65859 : (List.range' 65859 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65859.desc k)) = true := by decide +kernel
theorem cuts_B22_65923 : (List.range' 65923 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65923.desc k)) = true := by decide +kernel
theorem cuts_B22_65987 : (List.range' 65987 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_65987.desc k)) = true := by decide +kernel
theorem cuts_B22_66051 : (List.range' 66051 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66051.desc k)) = true := by decide +kernel
theorem cuts_B22_66115 : (List.range' 66115 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66115.desc k)) = true := by decide +kernel
theorem cuts_B22_66179 : (List.range' 66179 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66179.desc k)) = true := by decide +kernel
theorem cuts_B22_66243 : (List.range' 66243 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66243.desc k)) = true := by decide +kernel
theorem cuts_B22_66307 : (List.range' 66307 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66307.desc k)) = true := by decide +kernel
theorem cuts_B22_66371 : (List.range' 66371 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66371.desc k)) = true := by decide +kernel
theorem cuts_B22_66435 : (List.range' 66435 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66435.desc k)) = true := by decide +kernel
theorem cuts_B22_66499 : (List.range' 66499 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66499.desc k)) = true := by decide +kernel
theorem cuts_B22_66563 : (List.range' 66563 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66563.desc k)) = true := by decide +kernel
theorem cuts_B22_66627 : (List.range' 66627 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66627.desc k)) = true := by decide +kernel
theorem cuts_B22_66691 : (List.range' 66691 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66691.desc k)) = true := by decide +kernel
theorem cuts_B22_66755 : (List.range' 66755 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66755.desc k)) = true := by decide +kernel
theorem cuts_B22_66819 : (List.range' 66819 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66819.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B22_65347.desc 65347 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65411.desc 65411 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65475.desc 65475 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65539.desc 65539 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65603.desc 65603 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65667.desc 65667 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65731.desc 65731 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65795.desc 65795 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65859.desc 65859 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65923.desc 65923 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_65987.desc 65987 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66051.desc 66051 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66115.desc 66115 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66179.desc 66179 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66243.desc 66243 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66307.desc 66307 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66371.desc 66371 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66435.desc 66435 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66499.desc 66499 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66563.desc 66563 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66627.desc 66627 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66691.desc 66691 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66755.desc 66755 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66819.desc 66819 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 65347 66883 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65347.desc 72391 65347 64 Z3Tree.Checks.B22_65347.chunk_checked hfree) (csem_of_cuts cuts_B22_65347))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65411.desc 72391 65411 64 Z3Tree.Checks.B22_65411.chunk_checked hfree) (csem_of_cuts cuts_B22_65411))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65475.desc 72391 65475 64 Z3Tree.Checks.B22_65475.chunk_checked hfree) (csem_of_cuts cuts_B22_65475))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65539.desc 72391 65539 64 Z3Tree.Checks.B22_65539.chunk_checked hfree) (csem_of_cuts cuts_B22_65539))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65603.desc 72391 65603 64 Z3Tree.Checks.B22_65603.chunk_checked hfree) (csem_of_cuts cuts_B22_65603))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65667.desc 72391 65667 64 Z3Tree.Checks.B22_65667.chunk_checked hfree) (csem_of_cuts cuts_B22_65667))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65731.desc 72391 65731 64 Z3Tree.Checks.B22_65731.chunk_checked hfree) (csem_of_cuts cuts_B22_65731))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65795.desc 72391 65795 64 Z3Tree.Checks.B22_65795.chunk_checked hfree) (csem_of_cuts cuts_B22_65795))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65859.desc 72391 65859 64 Z3Tree.Checks.B22_65859.chunk_checked hfree) (csem_of_cuts cuts_B22_65859))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65923.desc 72391 65923 64 Z3Tree.Checks.B22_65923.chunk_checked hfree) (csem_of_cuts cuts_B22_65923))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_65987.desc 72391 65987 64 Z3Tree.Checks.B22_65987.chunk_checked hfree) (csem_of_cuts cuts_B22_65987))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66051.desc 72391 66051 64 Z3Tree.Checks.B22_66051.chunk_checked hfree) (csem_of_cuts cuts_B22_66051))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66115.desc 72391 66115 64 Z3Tree.Checks.B22_66115.chunk_checked hfree) (csem_of_cuts cuts_B22_66115))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66179.desc 72391 66179 64 Z3Tree.Checks.B22_66179.chunk_checked hfree) (csem_of_cuts cuts_B22_66179))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66243.desc 72391 66243 64 Z3Tree.Checks.B22_66243.chunk_checked hfree) (csem_of_cuts cuts_B22_66243))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66307.desc 72391 66307 64 Z3Tree.Checks.B22_66307.chunk_checked hfree) (csem_of_cuts cuts_B22_66307))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66371.desc 72391 66371 64 Z3Tree.Checks.B22_66371.chunk_checked hfree) (csem_of_cuts cuts_B22_66371))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66435.desc 72391 66435 64 Z3Tree.Checks.B22_66435.chunk_checked hfree) (csem_of_cuts cuts_B22_66435))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66499.desc 72391 66499 64 Z3Tree.Checks.B22_66499.chunk_checked hfree) (csem_of_cuts cuts_B22_66499))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66563.desc 72391 66563 64 Z3Tree.Checks.B22_66563.chunk_checked hfree) (csem_of_cuts cuts_B22_66563))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66627.desc 72391 66627 64 Z3Tree.Checks.B22_66627.chunk_checked hfree) (csem_of_cuts cuts_B22_66627))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66691.desc 72391 66691 64 Z3Tree.Checks.B22_66691.chunk_checked hfree) (csem_of_cuts cuts_B22_66691))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66755.desc 72391 66755 64 Z3Tree.Checks.B22_66755.chunk_checked hfree) (csem_of_cuts cuts_B22_66755))
    (bsem_mk (psem_of_all Z3Tree.Checks.B22_66819.desc 72391 66819 64 Z3Tree.Checks.B22_66819.chunk_checked hfree) (csem_of_cuts cuts_B22_66819))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB23_2
