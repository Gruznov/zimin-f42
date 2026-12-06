import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B20_53971
import Zimin.F42.Z3Tree.Checks.B20_54035
import Zimin.F42.Z3Tree.Checks.B20_54099
import Zimin.F42.Z3Tree.Checks.B20_54163
import Zimin.F42.Z3Tree.Checks.B20_54227
import Zimin.F42.Z3Tree.Checks.B20_54291
import Zimin.F42.Z3Tree.Checks.B20_54355
import Zimin.F42.Z3Tree.Checks.B20_54419
import Zimin.F42.Z3Tree.Checks.B20_54483
import Zimin.F42.Z3Tree.Checks.B20_54547
import Zimin.F42.Z3Tree.Checks.B20_54611
import Zimin.F42.Z3Tree.Checks.B20_54675
import Zimin.F42.Z3Tree.Checks.B20_54739
import Zimin.F42.Z3Tree.Checks.B20_54803

/-!
# Boundary and dictionary — G.SegB21_5: the check (C) and the pairs of the group SegB21_5

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 14
pieces, IDs 53971 … 54810, 981 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB21_5
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B20_53971 : (List.range' 53971 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_53971.desc k)) = true := by decide +kernel
theorem cuts_B20_54035 : (List.range' 54035 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54035.desc k)) = true := by decide +kernel
theorem cuts_B20_54099 : (List.range' 54099 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54099.desc k)) = true := by decide +kernel
theorem cuts_B20_54163 : (List.range' 54163 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54163.desc k)) = true := by decide +kernel
theorem cuts_B20_54227 : (List.range' 54227 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54227.desc k)) = true := by decide +kernel
theorem cuts_B20_54291 : (List.range' 54291 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54291.desc k)) = true := by decide +kernel
theorem cuts_B20_54355 : (List.range' 54355 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54355.desc k)) = true := by decide +kernel
theorem cuts_B20_54419 : (List.range' 54419 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54419.desc k)) = true := by decide +kernel
theorem cuts_B20_54483 : (List.range' 54483 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54483.desc k)) = true := by decide +kernel
theorem cuts_B20_54547 : (List.range' 54547 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54547.desc k)) = true := by decide +kernel
theorem cuts_B20_54611 : (List.range' 54611 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54611.desc k)) = true := by decide +kernel
theorem cuts_B20_54675 : (List.range' 54675 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54675.desc k)) = true := by decide +kernel
theorem cuts_B20_54739 : (List.range' 54739 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54739.desc k)) = true := by decide +kernel
theorem cuts_B20_54803 : (List.range' 54803 8).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_54803.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B20_53971.desc 53971 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54035.desc 54035 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54099.desc 54099 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54163.desc 54163 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54227.desc 54227 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54291.desc 54291 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54355.desc 54355 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54419.desc 54419 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54483.desc 54483 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54547.desc 54547 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54611.desc 54611 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54675.desc 54675 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54739.desc 54739 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_54803.desc 54803 8)))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 53971 54811 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_53971.desc 62275 53971 64 Z3Tree.Checks.B20_53971.chunk_checked hfree) (csem_of_cuts cuts_B20_53971))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54035.desc 62275 54035 64 Z3Tree.Checks.B20_54035.chunk_checked hfree) (csem_of_cuts cuts_B20_54035))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54099.desc 62275 54099 64 Z3Tree.Checks.B20_54099.chunk_checked hfree) (csem_of_cuts cuts_B20_54099))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54163.desc 62275 54163 64 Z3Tree.Checks.B20_54163.chunk_checked hfree) (csem_of_cuts cuts_B20_54163))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54227.desc 62275 54227 64 Z3Tree.Checks.B20_54227.chunk_checked hfree) (csem_of_cuts cuts_B20_54227))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54291.desc 62275 54291 64 Z3Tree.Checks.B20_54291.chunk_checked hfree) (csem_of_cuts cuts_B20_54291))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54355.desc 62275 54355 64 Z3Tree.Checks.B20_54355.chunk_checked hfree) (csem_of_cuts cuts_B20_54355))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54419.desc 62275 54419 64 Z3Tree.Checks.B20_54419.chunk_checked hfree) (csem_of_cuts cuts_B20_54419))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54483.desc 62275 54483 64 Z3Tree.Checks.B20_54483.chunk_checked hfree) (csem_of_cuts cuts_B20_54483))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54547.desc 62275 54547 64 Z3Tree.Checks.B20_54547.chunk_checked hfree) (csem_of_cuts cuts_B20_54547))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54611.desc 62275 54611 64 Z3Tree.Checks.B20_54611.chunk_checked hfree) (csem_of_cuts cuts_B20_54611))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54675.desc 62275 54675 64 Z3Tree.Checks.B20_54675.chunk_checked hfree) (csem_of_cuts cuts_B20_54675))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_54739.desc 62275 54739 64 Z3Tree.Checks.B20_54739.chunk_checked hfree) (csem_of_cuts cuts_B20_54739))
    (bsem_mk (psem_of_all Z3Tree.Checks.B20_54803.desc 62275 54803 8 Z3Tree.Checks.B20_54803.chunk_checked hfree) (csem_of_cuts cuts_B20_54803))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB21_5
