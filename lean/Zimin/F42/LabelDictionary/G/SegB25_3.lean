import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B24_74695
import Zimin.F42.Z3Tree.Checks.B24_74727
import Zimin.F42.Z3Tree.Checks.B24_74759
import Zimin.F42.Z3Tree.Checks.B24_74791
import Zimin.F42.Z3Tree.Checks.B24_74823
import Zimin.F42.Z3Tree.Checks.B24_74855
import Zimin.F42.Z3Tree.Checks.B24_74887
import Zimin.F42.Z3Tree.Checks.B24_74919
import Zimin.F42.Z3Tree.Checks.B24_74951
import Zimin.F42.Z3Tree.Checks.B24_74983
import Zimin.F42.Z3Tree.Checks.B24_75015

/-!
# Boundary and dictionary — G.SegB25_3: the check (C) and the pairs of the group SegB25_3

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 11
pieces, IDs 74695 … 75036, 505 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB25_3
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B24_74695 : (List.range' 74695 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74695.desc k)) = true := by decide +kernel
theorem cuts_B24_74727 : (List.range' 74727 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74727.desc k)) = true := by decide +kernel
theorem cuts_B24_74759 : (List.range' 74759 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74759.desc k)) = true := by decide +kernel
theorem cuts_B24_74791 : (List.range' 74791 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74791.desc k)) = true := by decide +kernel
theorem cuts_B24_74823 : (List.range' 74823 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74823.desc k)) = true := by decide +kernel
theorem cuts_B24_74855 : (List.range' 74855 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74855.desc k)) = true := by decide +kernel
theorem cuts_B24_74887 : (List.range' 74887 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74887.desc k)) = true := by decide +kernel
theorem cuts_B24_74919 : (List.range' 74919 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74919.desc k)) = true := by decide +kernel
theorem cuts_B24_74951 : (List.range' 74951 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74951.desc k)) = true := by decide +kernel
theorem cuts_B24_74983 : (List.range' 74983 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74983.desc k)) = true := by decide +kernel
theorem cuts_B24_75015 : (List.range' 75015 22).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_75015.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B24_74695.desc 74695 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74727.desc 74727 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74759.desc 74759 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74791.desc 74791 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74823.desc 74823 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74855.desc 74855 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74887.desc 74887 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74919.desc 74919 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74951.desc 74951 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74983.desc 74983 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_75015.desc 75015 22))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 74695 75037 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74695.desc 76469 74695 32 Z3Tree.Checks.B24_74695.chunk_checked hfree) (csem_of_cuts cuts_B24_74695))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74727.desc 76469 74727 32 Z3Tree.Checks.B24_74727.chunk_checked hfree) (csem_of_cuts cuts_B24_74727))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74759.desc 76469 74759 32 Z3Tree.Checks.B24_74759.chunk_checked hfree) (csem_of_cuts cuts_B24_74759))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74791.desc 76469 74791 32 Z3Tree.Checks.B24_74791.chunk_checked hfree) (csem_of_cuts cuts_B24_74791))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74823.desc 76469 74823 32 Z3Tree.Checks.B24_74823.chunk_checked hfree) (csem_of_cuts cuts_B24_74823))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74855.desc 76469 74855 32 Z3Tree.Checks.B24_74855.chunk_checked hfree) (csem_of_cuts cuts_B24_74855))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74887.desc 76469 74887 32 Z3Tree.Checks.B24_74887.chunk_checked hfree) (csem_of_cuts cuts_B24_74887))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74919.desc 76469 74919 32 Z3Tree.Checks.B24_74919.chunk_checked hfree) (csem_of_cuts cuts_B24_74919))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74951.desc 76469 74951 32 Z3Tree.Checks.B24_74951.chunk_checked hfree) (csem_of_cuts cuts_B24_74951))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74983.desc 76469 74983 32 Z3Tree.Checks.B24_74983.chunk_checked hfree) (csem_of_cuts cuts_B24_74983))
    (bsem_mk (psem_of_all Z3Tree.Checks.B24_75015.desc 76469 75015 22 Z3Tree.Checks.B24_75015.chunk_checked hfree) (csem_of_cuts cuts_B24_75015)))))))))))
end Zimin.F42.LabelDictionary.G.SegB25_3
