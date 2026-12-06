import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B25_75037
import Zimin.F42.Z3Tree.Checks.B25_75069
import Zimin.F42.Z3Tree.Checks.B25_75101
import Zimin.F42.Z3Tree.Checks.B25_75133
import Zimin.F42.Z3Tree.Checks.B25_75165
import Zimin.F42.Z3Tree.Checks.B25_75197
import Zimin.F42.Z3Tree.Checks.B25_75229
import Zimin.F42.Z3Tree.Checks.B25_75261
import Zimin.F42.Z3Tree.Checks.B25_75293
import Zimin.F42.Z3Tree.Checks.B25_75325
import Zimin.F42.Z3Tree.Checks.B25_75357
import Zimin.F42.Z3Tree.Checks.B25_75389
import Zimin.F42.Z3Tree.Checks.B25_75421
import Zimin.F42.Z3Tree.Checks.B25_75453
import Zimin.F42.Z3Tree.Checks.B25_75485
import Zimin.F42.Z3Tree.Checks.B25_75517
import Zimin.F42.Z3Tree.Checks.B25_75549
import Zimin.F42.Z3Tree.Checks.B25_75581
import Zimin.F42.Z3Tree.Checks.B25_75613
import Zimin.F42.Z3Tree.Checks.B25_75645
import Zimin.F42.Z3Tree.Checks.B25_75677
import Zimin.F42.Z3Tree.Checks.B25_75709
import Zimin.F42.Z3Tree.Checks.B25_75741
import Zimin.F42.Z3Tree.Checks.B25_75773

/-!
# Boundary and dictionary — G.SegB26_0: the check (C) and the pairs of the group SegB26_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 75037 … 75804, 1189 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB26_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B25_75037 : (List.range' 75037 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75037.desc k)) = true := by decide +kernel
theorem cuts_B25_75069 : (List.range' 75069 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75069.desc k)) = true := by decide +kernel
theorem cuts_B25_75101 : (List.range' 75101 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75101.desc k)) = true := by decide +kernel
theorem cuts_B25_75133 : (List.range' 75133 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75133.desc k)) = true := by decide +kernel
theorem cuts_B25_75165 : (List.range' 75165 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75165.desc k)) = true := by decide +kernel
theorem cuts_B25_75197 : (List.range' 75197 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75197.desc k)) = true := by decide +kernel
theorem cuts_B25_75229 : (List.range' 75229 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75229.desc k)) = true := by decide +kernel
theorem cuts_B25_75261 : (List.range' 75261 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75261.desc k)) = true := by decide +kernel
theorem cuts_B25_75293 : (List.range' 75293 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75293.desc k)) = true := by decide +kernel
theorem cuts_B25_75325 : (List.range' 75325 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75325.desc k)) = true := by decide +kernel
theorem cuts_B25_75357 : (List.range' 75357 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75357.desc k)) = true := by decide +kernel
theorem cuts_B25_75389 : (List.range' 75389 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75389.desc k)) = true := by decide +kernel
theorem cuts_B25_75421 : (List.range' 75421 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75421.desc k)) = true := by decide +kernel
theorem cuts_B25_75453 : (List.range' 75453 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75453.desc k)) = true := by decide +kernel
theorem cuts_B25_75485 : (List.range' 75485 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75485.desc k)) = true := by decide +kernel
theorem cuts_B25_75517 : (List.range' 75517 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75517.desc k)) = true := by decide +kernel
theorem cuts_B25_75549 : (List.range' 75549 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75549.desc k)) = true := by decide +kernel
theorem cuts_B25_75581 : (List.range' 75581 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75581.desc k)) = true := by decide +kernel
theorem cuts_B25_75613 : (List.range' 75613 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75613.desc k)) = true := by decide +kernel
theorem cuts_B25_75645 : (List.range' 75645 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75645.desc k)) = true := by decide +kernel
theorem cuts_B25_75677 : (List.range' 75677 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75677.desc k)) = true := by decide +kernel
theorem cuts_B25_75709 : (List.range' 75709 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75709.desc k)) = true := by decide +kernel
theorem cuts_B25_75741 : (List.range' 75741 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75741.desc k)) = true := by decide +kernel
theorem cuts_B25_75773 : (List.range' 75773 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75773.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B25_75037.desc 75037 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75069.desc 75069 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75101.desc 75101 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75133.desc 75133 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75165.desc 75165 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75197.desc 75197 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75229.desc 75229 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75261.desc 75261 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75293.desc 75293 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75325.desc 75325 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75357.desc 75357 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75389.desc 75389 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75421.desc 75421 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75453.desc 75453 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75485.desc 75485 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75517.desc 75517 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75549.desc 75549 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75581.desc 75581 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75613.desc 75613 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75645.desc 75645 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75677.desc 75677 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75709.desc 75709 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75741.desc 75741 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75773.desc 75773 32)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 75037 75805 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75037.desc 77109 75037 32 Z3Tree.Checks.B25_75037.chunk_checked hfree) (csem_of_cuts cuts_B25_75037))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75069.desc 77109 75069 32 Z3Tree.Checks.B25_75069.chunk_checked hfree) (csem_of_cuts cuts_B25_75069))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75101.desc 77109 75101 32 Z3Tree.Checks.B25_75101.chunk_checked hfree) (csem_of_cuts cuts_B25_75101))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75133.desc 77109 75133 32 Z3Tree.Checks.B25_75133.chunk_checked hfree) (csem_of_cuts cuts_B25_75133))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75165.desc 77109 75165 32 Z3Tree.Checks.B25_75165.chunk_checked hfree) (csem_of_cuts cuts_B25_75165))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75197.desc 77109 75197 32 Z3Tree.Checks.B25_75197.chunk_checked hfree) (csem_of_cuts cuts_B25_75197))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75229.desc 77109 75229 32 Z3Tree.Checks.B25_75229.chunk_checked hfree) (csem_of_cuts cuts_B25_75229))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75261.desc 77109 75261 32 Z3Tree.Checks.B25_75261.chunk_checked hfree) (csem_of_cuts cuts_B25_75261))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75293.desc 77109 75293 32 Z3Tree.Checks.B25_75293.chunk_checked hfree) (csem_of_cuts cuts_B25_75293))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75325.desc 77109 75325 32 Z3Tree.Checks.B25_75325.chunk_checked hfree) (csem_of_cuts cuts_B25_75325))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75357.desc 77109 75357 32 Z3Tree.Checks.B25_75357.chunk_checked hfree) (csem_of_cuts cuts_B25_75357))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75389.desc 77109 75389 32 Z3Tree.Checks.B25_75389.chunk_checked hfree) (csem_of_cuts cuts_B25_75389))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75421.desc 77109 75421 32 Z3Tree.Checks.B25_75421.chunk_checked hfree) (csem_of_cuts cuts_B25_75421))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75453.desc 77109 75453 32 Z3Tree.Checks.B25_75453.chunk_checked hfree) (csem_of_cuts cuts_B25_75453))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75485.desc 77109 75485 32 Z3Tree.Checks.B25_75485.chunk_checked hfree) (csem_of_cuts cuts_B25_75485))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75517.desc 77109 75517 32 Z3Tree.Checks.B25_75517.chunk_checked hfree) (csem_of_cuts cuts_B25_75517))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75549.desc 77109 75549 32 Z3Tree.Checks.B25_75549.chunk_checked hfree) (csem_of_cuts cuts_B25_75549))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75581.desc 77109 75581 32 Z3Tree.Checks.B25_75581.chunk_checked hfree) (csem_of_cuts cuts_B25_75581))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75613.desc 77109 75613 32 Z3Tree.Checks.B25_75613.chunk_checked hfree) (csem_of_cuts cuts_B25_75613))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75645.desc 77109 75645 32 Z3Tree.Checks.B25_75645.chunk_checked hfree) (csem_of_cuts cuts_B25_75645))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75677.desc 77109 75677 32 Z3Tree.Checks.B25_75677.chunk_checked hfree) (csem_of_cuts cuts_B25_75677))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75709.desc 77109 75709 32 Z3Tree.Checks.B25_75709.chunk_checked hfree) (csem_of_cuts cuts_B25_75709))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75741.desc 77109 75741 32 Z3Tree.Checks.B25_75741.chunk_checked hfree) (csem_of_cuts cuts_B25_75741))
    (bsem_mk (psem_of_all Z3Tree.Checks.B25_75773.desc 77109 75773 32 Z3Tree.Checks.B25_75773.chunk_checked hfree) (csem_of_cuts cuts_B25_75773))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB26_0
