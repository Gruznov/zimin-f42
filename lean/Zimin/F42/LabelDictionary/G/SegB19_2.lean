import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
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
# Boundary and dictionary — G.SegB19_2: the check (C) and the pairs of the group SegB19_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 19
pieces, IDs 35041 … 37410, 2227 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB19_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B18_35041 : (List.range' 35041 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35041.desc k)) = true := by decide +kernel
theorem cuts_B18_35169 : (List.range' 35169 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35169.desc k)) = true := by decide +kernel
theorem cuts_B18_35297 : (List.range' 35297 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35297.desc k)) = true := by decide +kernel
theorem cuts_B18_35425 : (List.range' 35425 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35425.desc k)) = true := by decide +kernel
theorem cuts_B18_35553 : (List.range' 35553 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35553.desc k)) = true := by decide +kernel
theorem cuts_B18_35681 : (List.range' 35681 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35681.desc k)) = true := by decide +kernel
theorem cuts_B18_35809 : (List.range' 35809 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35809.desc k)) = true := by decide +kernel
theorem cuts_B18_35937 : (List.range' 35937 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_35937.desc k)) = true := by decide +kernel
theorem cuts_B18_36065 : (List.range' 36065 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36065.desc k)) = true := by decide +kernel
theorem cuts_B18_36193 : (List.range' 36193 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36193.desc k)) = true := by decide +kernel
theorem cuts_B18_36321 : (List.range' 36321 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36321.desc k)) = true := by decide +kernel
theorem cuts_B18_36449 : (List.range' 36449 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36449.desc k)) = true := by decide +kernel
theorem cuts_B18_36577 : (List.range' 36577 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36577.desc k)) = true := by decide +kernel
theorem cuts_B18_36705 : (List.range' 36705 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36705.desc k)) = true := by decide +kernel
theorem cuts_B18_36833 : (List.range' 36833 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36833.desc k)) = true := by decide +kernel
theorem cuts_B18_36961 : (List.range' 36961 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_36961.desc k)) = true := by decide +kernel
theorem cuts_B18_37089 : (List.range' 37089 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_37089.desc k)) = true := by decide +kernel
theorem cuts_B18_37217 : (List.range' 37217 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_37217.desc k)) = true := by decide +kernel
theorem cuts_B18_37345 : (List.range' 37345 66).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_37345.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B18_35041.desc 35041 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_35169.desc 35169 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_35297.desc 35297 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_35425.desc 35425 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_35553.desc 35553 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_35681.desc 35681 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_35809.desc 35809 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_35937.desc 35937 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36065.desc 36065 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36193.desc 36193 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36321.desc 36321 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36449.desc 36449 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36577.desc 36577 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36705.desc 36705 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36833.desc 36833 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_36961.desc 36961 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_37089.desc 37089 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_37217.desc 37217 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_37345.desc 37345 66))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 35041 37411 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35041.desc 46291 35041 128 Z3Tree.Checks.B18_35041.chunk_checked hfree) (csem_of_cuts cuts_B18_35041))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35169.desc 46291 35169 128 Z3Tree.Checks.B18_35169.chunk_checked hfree) (csem_of_cuts cuts_B18_35169))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35297.desc 46291 35297 128 Z3Tree.Checks.B18_35297.chunk_checked hfree) (csem_of_cuts cuts_B18_35297))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35425.desc 46291 35425 128 Z3Tree.Checks.B18_35425.chunk_checked hfree) (csem_of_cuts cuts_B18_35425))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35553.desc 46291 35553 128 Z3Tree.Checks.B18_35553.chunk_checked hfree) (csem_of_cuts cuts_B18_35553))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35681.desc 46291 35681 128 Z3Tree.Checks.B18_35681.chunk_checked hfree) (csem_of_cuts cuts_B18_35681))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35809.desc 46291 35809 128 Z3Tree.Checks.B18_35809.chunk_checked hfree) (csem_of_cuts cuts_B18_35809))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_35937.desc 46291 35937 128 Z3Tree.Checks.B18_35937.chunk_checked hfree) (csem_of_cuts cuts_B18_35937))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36065.desc 46291 36065 128 Z3Tree.Checks.B18_36065.chunk_checked hfree) (csem_of_cuts cuts_B18_36065))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36193.desc 46291 36193 128 Z3Tree.Checks.B18_36193.chunk_checked hfree) (csem_of_cuts cuts_B18_36193))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36321.desc 46291 36321 128 Z3Tree.Checks.B18_36321.chunk_checked hfree) (csem_of_cuts cuts_B18_36321))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36449.desc 46291 36449 128 Z3Tree.Checks.B18_36449.chunk_checked hfree) (csem_of_cuts cuts_B18_36449))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36577.desc 46291 36577 128 Z3Tree.Checks.B18_36577.chunk_checked hfree) (csem_of_cuts cuts_B18_36577))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36705.desc 46291 36705 128 Z3Tree.Checks.B18_36705.chunk_checked hfree) (csem_of_cuts cuts_B18_36705))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36833.desc 46291 36833 128 Z3Tree.Checks.B18_36833.chunk_checked hfree) (csem_of_cuts cuts_B18_36833))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_36961.desc 46291 36961 128 Z3Tree.Checks.B18_36961.chunk_checked hfree) (csem_of_cuts cuts_B18_36961))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_37089.desc 46291 37089 128 Z3Tree.Checks.B18_37089.chunk_checked hfree) (csem_of_cuts cuts_B18_37089))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_37217.desc 46291 37217 128 Z3Tree.Checks.B18_37217.chunk_checked hfree) (csem_of_cuts cuts_B18_37217))
    (bsem_mk (psem_of_all Z3Tree.Checks.B18_37345.desc 46291 37345 66 Z3Tree.Checks.B18_37345.chunk_checked hfree) (csem_of_cuts cuts_B18_37345)))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB19_2
