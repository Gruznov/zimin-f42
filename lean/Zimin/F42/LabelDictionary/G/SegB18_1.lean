import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B17_24425
import Zimin.F42.Z3Tree.Checks.B17_24553
import Zimin.F42.Z3Tree.Checks.B17_24681
import Zimin.F42.Z3Tree.Checks.B17_24809
import Zimin.F42.Z3Tree.Checks.B17_24937
import Zimin.F42.Z3Tree.Checks.B17_25065
import Zimin.F42.Z3Tree.Checks.B17_25193
import Zimin.F42.Z3Tree.Checks.B17_25321
import Zimin.F42.Z3Tree.Checks.B17_25449
import Zimin.F42.Z3Tree.Checks.B17_25577
import Zimin.F42.Z3Tree.Checks.B17_25705
import Zimin.F42.Z3Tree.Checks.B17_25833
import Zimin.F42.Z3Tree.Checks.B17_25961
import Zimin.F42.Z3Tree.Checks.B17_26089
import Zimin.F42.Z3Tree.Checks.B17_26217
import Zimin.F42.Z3Tree.Checks.B17_26345
import Zimin.F42.Z3Tree.Checks.B17_26473
import Zimin.F42.Z3Tree.Checks.B17_26601
import Zimin.F42.Z3Tree.Checks.B17_26729
import Zimin.F42.Z3Tree.Checks.B17_26857
import Zimin.F42.Z3Tree.Checks.B17_26985
import Zimin.F42.Z3Tree.Checks.B17_27113
import Zimin.F42.Z3Tree.Checks.B17_27241
import Zimin.F42.Z3Tree.Checks.B17_27369

/-!
# Boundary and dictionary — G.SegB18_1: the check (C) and the pairs of the group SegB18_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 24425 … 27496, 2657 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB18_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B17_24425 : (List.range' 24425 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24425.desc k)) = true := by decide +kernel
theorem cuts_B17_24553 : (List.range' 24553 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24553.desc k)) = true := by decide +kernel
theorem cuts_B17_24681 : (List.range' 24681 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24681.desc k)) = true := by decide +kernel
theorem cuts_B17_24809 : (List.range' 24809 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24809.desc k)) = true := by decide +kernel
theorem cuts_B17_24937 : (List.range' 24937 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24937.desc k)) = true := by decide +kernel
theorem cuts_B17_25065 : (List.range' 25065 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25065.desc k)) = true := by decide +kernel
theorem cuts_B17_25193 : (List.range' 25193 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25193.desc k)) = true := by decide +kernel
theorem cuts_B17_25321 : (List.range' 25321 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25321.desc k)) = true := by decide +kernel
theorem cuts_B17_25449 : (List.range' 25449 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25449.desc k)) = true := by decide +kernel
theorem cuts_B17_25577 : (List.range' 25577 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25577.desc k)) = true := by decide +kernel
theorem cuts_B17_25705 : (List.range' 25705 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25705.desc k)) = true := by decide +kernel
theorem cuts_B17_25833 : (List.range' 25833 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25833.desc k)) = true := by decide +kernel
theorem cuts_B17_25961 : (List.range' 25961 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_25961.desc k)) = true := by decide +kernel
theorem cuts_B17_26089 : (List.range' 26089 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26089.desc k)) = true := by decide +kernel
theorem cuts_B17_26217 : (List.range' 26217 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26217.desc k)) = true := by decide +kernel
theorem cuts_B17_26345 : (List.range' 26345 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26345.desc k)) = true := by decide +kernel
theorem cuts_B17_26473 : (List.range' 26473 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26473.desc k)) = true := by decide +kernel
theorem cuts_B17_26601 : (List.range' 26601 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26601.desc k)) = true := by decide +kernel
theorem cuts_B17_26729 : (List.range' 26729 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26729.desc k)) = true := by decide +kernel
theorem cuts_B17_26857 : (List.range' 26857 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26857.desc k)) = true := by decide +kernel
theorem cuts_B17_26985 : (List.range' 26985 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_26985.desc k)) = true := by decide +kernel
theorem cuts_B17_27113 : (List.range' 27113 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_27113.desc k)) = true := by decide +kernel
theorem cuts_B17_27241 : (List.range' 27241 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_27241.desc k)) = true := by decide +kernel
theorem cuts_B17_27369 : (List.range' 27369 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_27369.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B17_24425.desc 24425 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_24553.desc 24553 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_24681.desc 24681 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_24809.desc 24809 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_24937.desc 24937 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25065.desc 25065 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25193.desc 25193 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25321.desc 25321 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25449.desc 25449 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25577.desc 25577 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25705.desc 25705 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25833.desc 25833 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_25961.desc 25961 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26089.desc 26089 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26217.desc 26217 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26345.desc 26345 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26473.desc 26473 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26601.desc 26601 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26729.desc 26729 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26857.desc 26857 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_26985.desc 26985 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_27113.desc 27113 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_27241.desc 27241 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_27369.desc 27369 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 24425 27497 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_24425.desc 37411 24425 128 Z3Tree.Checks.B17_24425.chunk_checked hfree) (csem_of_cuts cuts_B17_24425))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_24553.desc 37411 24553 128 Z3Tree.Checks.B17_24553.chunk_checked hfree) (csem_of_cuts cuts_B17_24553))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_24681.desc 37411 24681 128 Z3Tree.Checks.B17_24681.chunk_checked hfree) (csem_of_cuts cuts_B17_24681))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_24809.desc 37411 24809 128 Z3Tree.Checks.B17_24809.chunk_checked hfree) (csem_of_cuts cuts_B17_24809))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_24937.desc 37411 24937 128 Z3Tree.Checks.B17_24937.chunk_checked hfree) (csem_of_cuts cuts_B17_24937))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25065.desc 37411 25065 128 Z3Tree.Checks.B17_25065.chunk_checked hfree) (csem_of_cuts cuts_B17_25065))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25193.desc 37411 25193 128 Z3Tree.Checks.B17_25193.chunk_checked hfree) (csem_of_cuts cuts_B17_25193))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25321.desc 37411 25321 128 Z3Tree.Checks.B17_25321.chunk_checked hfree) (csem_of_cuts cuts_B17_25321))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25449.desc 37411 25449 128 Z3Tree.Checks.B17_25449.chunk_checked hfree) (csem_of_cuts cuts_B17_25449))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25577.desc 37411 25577 128 Z3Tree.Checks.B17_25577.chunk_checked hfree) (csem_of_cuts cuts_B17_25577))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25705.desc 37411 25705 128 Z3Tree.Checks.B17_25705.chunk_checked hfree) (csem_of_cuts cuts_B17_25705))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25833.desc 37411 25833 128 Z3Tree.Checks.B17_25833.chunk_checked hfree) (csem_of_cuts cuts_B17_25833))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_25961.desc 37411 25961 128 Z3Tree.Checks.B17_25961.chunk_checked hfree) (csem_of_cuts cuts_B17_25961))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26089.desc 37411 26089 128 Z3Tree.Checks.B17_26089.chunk_checked hfree) (csem_of_cuts cuts_B17_26089))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26217.desc 37411 26217 128 Z3Tree.Checks.B17_26217.chunk_checked hfree) (csem_of_cuts cuts_B17_26217))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26345.desc 37411 26345 128 Z3Tree.Checks.B17_26345.chunk_checked hfree) (csem_of_cuts cuts_B17_26345))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26473.desc 37411 26473 128 Z3Tree.Checks.B17_26473.chunk_checked hfree) (csem_of_cuts cuts_B17_26473))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26601.desc 37411 26601 128 Z3Tree.Checks.B17_26601.chunk_checked hfree) (csem_of_cuts cuts_B17_26601))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26729.desc 37411 26729 128 Z3Tree.Checks.B17_26729.chunk_checked hfree) (csem_of_cuts cuts_B17_26729))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26857.desc 37411 26857 128 Z3Tree.Checks.B17_26857.chunk_checked hfree) (csem_of_cuts cuts_B17_26857))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_26985.desc 37411 26985 128 Z3Tree.Checks.B17_26985.chunk_checked hfree) (csem_of_cuts cuts_B17_26985))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_27113.desc 37411 27113 128 Z3Tree.Checks.B17_27113.chunk_checked hfree) (csem_of_cuts cuts_B17_27113))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_27241.desc 37411 27241 128 Z3Tree.Checks.B17_27241.chunk_checked hfree) (csem_of_cuts cuts_B17_27241))
    (bsem_mk (psem_of_all Z3Tree.Checks.B17_27369.desc 37411 27369 128 Z3Tree.Checks.B17_27369.chunk_checked hfree) (csem_of_cuts cuts_B17_27369))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB18_1
