import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B13_04219
import Zimin.F42.Z3Tree.Checks.B13_04347
import Zimin.F42.Z3Tree.Checks.B13_04475
import Zimin.F42.Z3Tree.Checks.B13_04603
import Zimin.F42.Z3Tree.Checks.B13_04731
import Zimin.F42.Z3Tree.Checks.B13_04859
import Zimin.F42.Z3Tree.Checks.B13_04987
import Zimin.F42.Z3Tree.Checks.B13_05115
import Zimin.F42.Z3Tree.Checks.B13_05243
import Zimin.F42.Z3Tree.Checks.B13_05371
import Zimin.F42.Z3Tree.Checks.B13_05499
import Zimin.F42.Z3Tree.Checks.B13_05627
import Zimin.F42.Z3Tree.Checks.B13_05755
import Zimin.F42.Z3Tree.Checks.B13_05883
import Zimin.F42.Z3Tree.Checks.B13_06011
import Zimin.F42.Z3Tree.Checks.B13_06139
import Zimin.F42.Z3Tree.Checks.B13_06267
import Zimin.F42.Z3Tree.Checks.B13_06395
import Zimin.F42.Z3Tree.Checks.B13_06523
import Zimin.F42.Z3Tree.Checks.B13_06651

/-!
# Boundary and dictionary — G.SegB14_0: the check (C) and the pairs of the group SegB14_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 20
pieces, IDs 4219 … 6702, 1408 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB14_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B13_04219 : (List.range' 4219 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_04219.desc k)) = true := by decide +kernel
theorem cuts_B13_04347 : (List.range' 4347 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_04347.desc k)) = true := by decide +kernel
theorem cuts_B13_04475 : (List.range' 4475 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_04475.desc k)) = true := by decide +kernel
theorem cuts_B13_04603 : (List.range' 4603 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_04603.desc k)) = true := by decide +kernel
theorem cuts_B13_04731 : (List.range' 4731 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_04731.desc k)) = true := by decide +kernel
theorem cuts_B13_04859 : (List.range' 4859 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_04859.desc k)) = true := by decide +kernel
theorem cuts_B13_04987 : (List.range' 4987 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_04987.desc k)) = true := by decide +kernel
theorem cuts_B13_05115 : (List.range' 5115 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_05115.desc k)) = true := by decide +kernel
theorem cuts_B13_05243 : (List.range' 5243 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_05243.desc k)) = true := by decide +kernel
theorem cuts_B13_05371 : (List.range' 5371 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_05371.desc k)) = true := by decide +kernel
theorem cuts_B13_05499 : (List.range' 5499 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_05499.desc k)) = true := by decide +kernel
theorem cuts_B13_05627 : (List.range' 5627 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_05627.desc k)) = true := by decide +kernel
theorem cuts_B13_05755 : (List.range' 5755 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_05755.desc k)) = true := by decide +kernel
theorem cuts_B13_05883 : (List.range' 5883 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_05883.desc k)) = true := by decide +kernel
theorem cuts_B13_06011 : (List.range' 6011 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_06011.desc k)) = true := by decide +kernel
theorem cuts_B13_06139 : (List.range' 6139 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_06139.desc k)) = true := by decide +kernel
theorem cuts_B13_06267 : (List.range' 6267 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_06267.desc k)) = true := by decide +kernel
theorem cuts_B13_06395 : (List.range' 6395 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_06395.desc k)) = true := by decide +kernel
theorem cuts_B13_06523 : (List.range' 6523 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_06523.desc k)) = true := by decide +kernel
theorem cuts_B13_06651 : (List.range' 6651 52).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B13_06651.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B13_04219.desc 4219 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_04347.desc 4347 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_04475.desc 4475 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_04603.desc 4603 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_04731.desc 4731 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_04859.desc 4859 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_04987.desc 4987 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_05115.desc 5115 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_05243.desc 5243 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_05371.desc 5371 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_05499.desc 5499 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_05627.desc 5627 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_05755.desc 5755 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_05883.desc 5883 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_06011.desc 6011 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_06139.desc 6139 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_06267.desc 6267 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_06395.desc 6395 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_06523.desc 6523 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B13_06651.desc 6651 52)))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 4219 6703 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_04219.desc 10263 4219 128 Z3Tree.Checks.B13_04219.chunk_checked hfree) (csem_of_cuts cuts_B13_04219))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_04347.desc 10263 4347 128 Z3Tree.Checks.B13_04347.chunk_checked hfree) (csem_of_cuts cuts_B13_04347))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_04475.desc 10263 4475 128 Z3Tree.Checks.B13_04475.chunk_checked hfree) (csem_of_cuts cuts_B13_04475))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_04603.desc 10263 4603 128 Z3Tree.Checks.B13_04603.chunk_checked hfree) (csem_of_cuts cuts_B13_04603))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_04731.desc 10263 4731 128 Z3Tree.Checks.B13_04731.chunk_checked hfree) (csem_of_cuts cuts_B13_04731))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_04859.desc 10263 4859 128 Z3Tree.Checks.B13_04859.chunk_checked hfree) (csem_of_cuts cuts_B13_04859))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_04987.desc 10263 4987 128 Z3Tree.Checks.B13_04987.chunk_checked hfree) (csem_of_cuts cuts_B13_04987))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_05115.desc 10263 5115 128 Z3Tree.Checks.B13_05115.chunk_checked hfree) (csem_of_cuts cuts_B13_05115))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_05243.desc 10263 5243 128 Z3Tree.Checks.B13_05243.chunk_checked hfree) (csem_of_cuts cuts_B13_05243))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_05371.desc 10263 5371 128 Z3Tree.Checks.B13_05371.chunk_checked hfree) (csem_of_cuts cuts_B13_05371))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_05499.desc 10263 5499 128 Z3Tree.Checks.B13_05499.chunk_checked hfree) (csem_of_cuts cuts_B13_05499))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_05627.desc 10263 5627 128 Z3Tree.Checks.B13_05627.chunk_checked hfree) (csem_of_cuts cuts_B13_05627))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_05755.desc 10263 5755 128 Z3Tree.Checks.B13_05755.chunk_checked hfree) (csem_of_cuts cuts_B13_05755))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_05883.desc 10263 5883 128 Z3Tree.Checks.B13_05883.chunk_checked hfree) (csem_of_cuts cuts_B13_05883))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_06011.desc 10263 6011 128 Z3Tree.Checks.B13_06011.chunk_checked hfree) (csem_of_cuts cuts_B13_06011))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_06139.desc 10263 6139 128 Z3Tree.Checks.B13_06139.chunk_checked hfree) (csem_of_cuts cuts_B13_06139))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_06267.desc 10263 6267 128 Z3Tree.Checks.B13_06267.chunk_checked hfree) (csem_of_cuts cuts_B13_06267))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_06395.desc 10263 6395 128 Z3Tree.Checks.B13_06395.chunk_checked hfree) (csem_of_cuts cuts_B13_06395))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B13_06523.desc 10263 6523 128 Z3Tree.Checks.B13_06523.chunk_checked hfree) (csem_of_cuts cuts_B13_06523))
    (bsem_mk (psem_of_all Z3Tree.Checks.B13_06651.desc 10263 6651 52 Z3Tree.Checks.B13_06651.chunk_checked hfree) (csem_of_cuts cuts_B13_06651))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB14_0
