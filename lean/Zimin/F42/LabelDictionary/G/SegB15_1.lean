import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B14_09775
import Zimin.F42.Z3Tree.Checks.B14_09903
import Zimin.F42.Z3Tree.Checks.B14_10031
import Zimin.F42.Z3Tree.Checks.B14_10159

/-!
# Boundary and dictionary — G.SegB15_1: the check (C) and the pairs of the group SegB15_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 4
pieces, IDs 9775 … 10262, 335 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB15_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B14_09775 : (List.range' 9775 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09775.desc k)) = true := by decide +kernel
theorem cuts_B14_09903 : (List.range' 9903 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09903.desc k)) = true := by decide +kernel
theorem cuts_B14_10031 : (List.range' 10031 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_10031.desc k)) = true := by decide +kernel
theorem cuts_B14_10159 : (List.range' 10159 104).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_10159.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B14_09775.desc 9775 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_09903.desc 9903 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_10031.desc 10031 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_10159.desc 10159 104)))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 9775 10263 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_09775.desc 15115 9775 128 Z3Tree.Checks.B14_09775.chunk_checked hfree) (csem_of_cuts cuts_B14_09775))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_09903.desc 15115 9903 128 Z3Tree.Checks.B14_09903.chunk_checked hfree) (csem_of_cuts cuts_B14_09903))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_10031.desc 15115 10031 128 Z3Tree.Checks.B14_10031.chunk_checked hfree) (csem_of_cuts cuts_B14_10031))
    (bsem_mk (psem_of_all Z3Tree.Checks.B14_10159.desc 15115 10159 104 Z3Tree.Checks.B14_10159.chunk_checked hfree) (csem_of_cuts cuts_B14_10159))))
end Zimin.F42.LabelDictionary.G.SegB15_1
