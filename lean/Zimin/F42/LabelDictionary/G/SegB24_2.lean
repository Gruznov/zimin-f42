import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B23_71291
import Zimin.F42.Z3Tree.Checks.B23_71355
import Zimin.F42.Z3Tree.Checks.B23_71419
import Zimin.F42.Z3Tree.Checks.B23_71483
import Zimin.F42.Z3Tree.Checks.B23_71547
import Zimin.F42.Z3Tree.Checks.B23_71611
import Zimin.F42.Z3Tree.Checks.B23_71675
import Zimin.F42.Z3Tree.Checks.B23_71739
import Zimin.F42.Z3Tree.Checks.B23_71803
import Zimin.F42.Z3Tree.Checks.B23_71867
import Zimin.F42.Z3Tree.Checks.B23_71931
import Zimin.F42.Z3Tree.Checks.B23_71995
import Zimin.F42.Z3Tree.Checks.B23_72059
import Zimin.F42.Z3Tree.Checks.B23_72123
import Zimin.F42.Z3Tree.Checks.B23_72187
import Zimin.F42.Z3Tree.Checks.B23_72251
import Zimin.F42.Z3Tree.Checks.B23_72315
import Zimin.F42.Z3Tree.Checks.B23_72379

/-!
# Boundary and dictionary — G.SegB24_2: the check (C) and the pairs of the group SegB24_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 18
pieces, IDs 71291 … 72390, 1512 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB24_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B23_71291 : (List.range' 71291 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71291.desc k)) = true := by decide +kernel
theorem cuts_B23_71355 : (List.range' 71355 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71355.desc k)) = true := by decide +kernel
theorem cuts_B23_71419 : (List.range' 71419 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71419.desc k)) = true := by decide +kernel
theorem cuts_B23_71483 : (List.range' 71483 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71483.desc k)) = true := by decide +kernel
theorem cuts_B23_71547 : (List.range' 71547 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71547.desc k)) = true := by decide +kernel
theorem cuts_B23_71611 : (List.range' 71611 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71611.desc k)) = true := by decide +kernel
theorem cuts_B23_71675 : (List.range' 71675 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71675.desc k)) = true := by decide +kernel
theorem cuts_B23_71739 : (List.range' 71739 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71739.desc k)) = true := by decide +kernel
theorem cuts_B23_71803 : (List.range' 71803 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71803.desc k)) = true := by decide +kernel
theorem cuts_B23_71867 : (List.range' 71867 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71867.desc k)) = true := by decide +kernel
theorem cuts_B23_71931 : (List.range' 71931 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71931.desc k)) = true := by decide +kernel
theorem cuts_B23_71995 : (List.range' 71995 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71995.desc k)) = true := by decide +kernel
theorem cuts_B23_72059 : (List.range' 72059 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_72059.desc k)) = true := by decide +kernel
theorem cuts_B23_72123 : (List.range' 72123 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_72123.desc k)) = true := by decide +kernel
theorem cuts_B23_72187 : (List.range' 72187 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_72187.desc k)) = true := by decide +kernel
theorem cuts_B23_72251 : (List.range' 72251 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_72251.desc k)) = true := by decide +kernel
theorem cuts_B23_72315 : (List.range' 72315 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_72315.desc k)) = true := by decide +kernel
theorem cuts_B23_72379 : (List.range' 72379 12).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_72379.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B23_71291.desc 71291 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71355.desc 71355 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71419.desc 71419 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71483.desc 71483 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71547.desc 71547 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71611.desc 71611 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71675.desc 71675 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71739.desc 71739 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71803.desc 71803 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71867.desc 71867 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71931.desc 71931 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71995.desc 71995 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_72059.desc 72059 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_72123.desc 72123 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_72187.desc 72187 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_72251.desc 72251 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_72315.desc 72315 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_72379.desc 72379 12)))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 71291 72391 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71291.desc 75037 71291 64 Z3Tree.Checks.B23_71291.chunk_checked hfree) (csem_of_cuts cuts_B23_71291))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71355.desc 75037 71355 64 Z3Tree.Checks.B23_71355.chunk_checked hfree) (csem_of_cuts cuts_B23_71355))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71419.desc 75037 71419 64 Z3Tree.Checks.B23_71419.chunk_checked hfree) (csem_of_cuts cuts_B23_71419))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71483.desc 75037 71483 64 Z3Tree.Checks.B23_71483.chunk_checked hfree) (csem_of_cuts cuts_B23_71483))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71547.desc 75037 71547 64 Z3Tree.Checks.B23_71547.chunk_checked hfree) (csem_of_cuts cuts_B23_71547))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71611.desc 75037 71611 64 Z3Tree.Checks.B23_71611.chunk_checked hfree) (csem_of_cuts cuts_B23_71611))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71675.desc 75037 71675 64 Z3Tree.Checks.B23_71675.chunk_checked hfree) (csem_of_cuts cuts_B23_71675))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71739.desc 75037 71739 64 Z3Tree.Checks.B23_71739.chunk_checked hfree) (csem_of_cuts cuts_B23_71739))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71803.desc 75037 71803 64 Z3Tree.Checks.B23_71803.chunk_checked hfree) (csem_of_cuts cuts_B23_71803))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71867.desc 75037 71867 64 Z3Tree.Checks.B23_71867.chunk_checked hfree) (csem_of_cuts cuts_B23_71867))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71931.desc 75037 71931 64 Z3Tree.Checks.B23_71931.chunk_checked hfree) (csem_of_cuts cuts_B23_71931))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71995.desc 75037 71995 64 Z3Tree.Checks.B23_71995.chunk_checked hfree) (csem_of_cuts cuts_B23_71995))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_72059.desc 75037 72059 64 Z3Tree.Checks.B23_72059.chunk_checked hfree) (csem_of_cuts cuts_B23_72059))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_72123.desc 75037 72123 64 Z3Tree.Checks.B23_72123.chunk_checked hfree) (csem_of_cuts cuts_B23_72123))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_72187.desc 75037 72187 64 Z3Tree.Checks.B23_72187.chunk_checked hfree) (csem_of_cuts cuts_B23_72187))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_72251.desc 75037 72251 64 Z3Tree.Checks.B23_72251.chunk_checked hfree) (csem_of_cuts cuts_B23_72251))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_72315.desc 75037 72315 64 Z3Tree.Checks.B23_72315.chunk_checked hfree) (csem_of_cuts cuts_B23_72315))
    (bsem_mk (psem_of_all Z3Tree.Checks.B23_72379.desc 75037 72379 12 Z3Tree.Checks.B23_72379.chunk_checked hfree) (csem_of_cuts cuts_B23_72379))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB24_2
