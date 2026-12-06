import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Full.Checks.Branch24
import Zimin.F42.Z3Tree.Checks.B23_68219
import Zimin.F42.Z3Tree.Checks.B23_68283
import Zimin.F42.Z3Tree.Checks.B23_68347
import Zimin.F42.Z3Tree.Checks.B23_68411
import Zimin.F42.Z3Tree.Checks.B23_68475
import Zimin.F42.Z3Tree.Checks.B23_68539
import Zimin.F42.Z3Tree.Checks.B23_68603
import Zimin.F42.Z3Tree.Checks.B23_68667
import Zimin.F42.Z3Tree.Checks.B23_68731
import Zimin.F42.Z3Tree.Checks.B23_68795
import Zimin.F42.Z3Tree.Checks.B23_68859
import Zimin.F42.Z3Tree.Checks.B23_68923
import Zimin.F42.Z3Tree.Checks.B23_68987
import Zimin.F42.Z3Tree.Checks.B23_69051
import Zimin.F42.Z3Tree.Checks.B23_69115
import Zimin.F42.Z3Tree.Checks.B23_69179
import Zimin.F42.Z3Tree.Checks.B23_69243
import Zimin.F42.Z3Tree.Checks.B23_69307
import Zimin.F42.Z3Tree.Checks.B23_69371
import Zimin.F42.Z3Tree.Checks.B23_69435
import Zimin.F42.Z3Tree.Checks.B23_69499
import Zimin.F42.Z3Tree.Checks.B23_69563
import Zimin.F42.Z3Tree.Checks.B23_69627
import Zimin.F42.Z3Tree.Checks.B23_69691

/-!
# Boundary and dictionary — G.SegB24_0: the check (C) and the pairs of the group SegB24_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. The
check module `Branch24` enters through `psem_of_brOkKN`. 25 pieces, IDs 68187 … 69754, 2132 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB24_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_Branch24 : (List.range' 68187 32).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_B23_68219 : (List.range' 68219 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68219.desc k)) = true := by decide +kernel
theorem cuts_B23_68283 : (List.range' 68283 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68283.desc k)) = true := by decide +kernel
theorem cuts_B23_68347 : (List.range' 68347 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68347.desc k)) = true := by decide +kernel
theorem cuts_B23_68411 : (List.range' 68411 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68411.desc k)) = true := by decide +kernel
theorem cuts_B23_68475 : (List.range' 68475 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68475.desc k)) = true := by decide +kernel
theorem cuts_B23_68539 : (List.range' 68539 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68539.desc k)) = true := by decide +kernel
theorem cuts_B23_68603 : (List.range' 68603 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68603.desc k)) = true := by decide +kernel
theorem cuts_B23_68667 : (List.range' 68667 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68667.desc k)) = true := by decide +kernel
theorem cuts_B23_68731 : (List.range' 68731 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68731.desc k)) = true := by decide +kernel
theorem cuts_B23_68795 : (List.range' 68795 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68795.desc k)) = true := by decide +kernel
theorem cuts_B23_68859 : (List.range' 68859 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68859.desc k)) = true := by decide +kernel
theorem cuts_B23_68923 : (List.range' 68923 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68923.desc k)) = true := by decide +kernel
theorem cuts_B23_68987 : (List.range' 68987 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_68987.desc k)) = true := by decide +kernel
theorem cuts_B23_69051 : (List.range' 69051 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69051.desc k)) = true := by decide +kernel
theorem cuts_B23_69115 : (List.range' 69115 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69115.desc k)) = true := by decide +kernel
theorem cuts_B23_69179 : (List.range' 69179 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69179.desc k)) = true := by decide +kernel
theorem cuts_B23_69243 : (List.range' 69243 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69243.desc k)) = true := by decide +kernel
theorem cuts_B23_69307 : (List.range' 69307 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69307.desc k)) = true := by decide +kernel
theorem cuts_B23_69371 : (List.range' 69371 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69371.desc k)) = true := by decide +kernel
theorem cuts_B23_69435 : (List.range' 69435 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69435.desc k)) = true := by decide +kernel
theorem cuts_B23_69499 : (List.range' 69499 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69499.desc k)) = true := by decide +kernel
theorem cuts_B23_69563 : (List.range' 69563 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69563.desc k)) = true := by decide +kernel
theorem cuts_B23_69627 : (List.range' 69627 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69627.desc k)) = true := by decide +kernel
theorem cuts_B23_69691 : (List.range' 69691 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69691.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 br3N 68187 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68219.desc 68219 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68283.desc 68283 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68347.desc 68347 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68411.desc 68411 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68475.desc 68475 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68539.desc 68539 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68603.desc 68603 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68667.desc 68667 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68731.desc 68731 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68795.desc 68795 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68859.desc 68859 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68923.desc 68923 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_68987.desc 68987 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69051.desc 69051 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69115.desc 69115 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69179.desc 69179 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69243.desc 69243 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69307.desc 69307 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69371.desc 69371 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69435.desc 69435 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69499.desc 69499 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69563.desc 69563 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69627.desc 69627 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69691.desc 69691 64))))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 68187 69755 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 75037 68187 32 Z3Full.Checks.Branch24.chunk_checked hfree) (csem_of_cuts cuts_Branch24))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68219.desc 75037 68219 64 Z3Tree.Checks.B23_68219.chunk_checked hfree) (csem_of_cuts cuts_B23_68219))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68283.desc 75037 68283 64 Z3Tree.Checks.B23_68283.chunk_checked hfree) (csem_of_cuts cuts_B23_68283))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68347.desc 75037 68347 64 Z3Tree.Checks.B23_68347.chunk_checked hfree) (csem_of_cuts cuts_B23_68347))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68411.desc 75037 68411 64 Z3Tree.Checks.B23_68411.chunk_checked hfree) (csem_of_cuts cuts_B23_68411))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68475.desc 75037 68475 64 Z3Tree.Checks.B23_68475.chunk_checked hfree) (csem_of_cuts cuts_B23_68475))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68539.desc 75037 68539 64 Z3Tree.Checks.B23_68539.chunk_checked hfree) (csem_of_cuts cuts_B23_68539))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68603.desc 75037 68603 64 Z3Tree.Checks.B23_68603.chunk_checked hfree) (csem_of_cuts cuts_B23_68603))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68667.desc 75037 68667 64 Z3Tree.Checks.B23_68667.chunk_checked hfree) (csem_of_cuts cuts_B23_68667))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68731.desc 75037 68731 64 Z3Tree.Checks.B23_68731.chunk_checked hfree) (csem_of_cuts cuts_B23_68731))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68795.desc 75037 68795 64 Z3Tree.Checks.B23_68795.chunk_checked hfree) (csem_of_cuts cuts_B23_68795))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68859.desc 75037 68859 64 Z3Tree.Checks.B23_68859.chunk_checked hfree) (csem_of_cuts cuts_B23_68859))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68923.desc 75037 68923 64 Z3Tree.Checks.B23_68923.chunk_checked hfree) (csem_of_cuts cuts_B23_68923))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_68987.desc 75037 68987 64 Z3Tree.Checks.B23_68987.chunk_checked hfree) (csem_of_cuts cuts_B23_68987))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69051.desc 75037 69051 64 Z3Tree.Checks.B23_69051.chunk_checked hfree) (csem_of_cuts cuts_B23_69051))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69115.desc 75037 69115 64 Z3Tree.Checks.B23_69115.chunk_checked hfree) (csem_of_cuts cuts_B23_69115))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69179.desc 75037 69179 64 Z3Tree.Checks.B23_69179.chunk_checked hfree) (csem_of_cuts cuts_B23_69179))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69243.desc 75037 69243 64 Z3Tree.Checks.B23_69243.chunk_checked hfree) (csem_of_cuts cuts_B23_69243))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69307.desc 75037 69307 64 Z3Tree.Checks.B23_69307.chunk_checked hfree) (csem_of_cuts cuts_B23_69307))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69371.desc 75037 69371 64 Z3Tree.Checks.B23_69371.chunk_checked hfree) (csem_of_cuts cuts_B23_69371))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69435.desc 75037 69435 64 Z3Tree.Checks.B23_69435.chunk_checked hfree) (csem_of_cuts cuts_B23_69435))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69499.desc 75037 69499 64 Z3Tree.Checks.B23_69499.chunk_checked hfree) (csem_of_cuts cuts_B23_69499))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69563.desc 75037 69563 64 Z3Tree.Checks.B23_69563.chunk_checked hfree) (csem_of_cuts cuts_B23_69563))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69627.desc 75037 69627 64 Z3Tree.Checks.B23_69627.chunk_checked hfree) (csem_of_cuts cuts_B23_69627))
    (bsem_mk (psem_of_all Z3Tree.Checks.B23_69691.desc 75037 69691 64 Z3Tree.Checks.B23_69691.chunk_checked hfree) (csem_of_cuts cuts_B23_69691)))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB24_0
