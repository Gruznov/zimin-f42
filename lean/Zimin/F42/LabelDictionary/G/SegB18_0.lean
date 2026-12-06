import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B17_21353
import Zimin.F42.Z3Tree.Checks.B17_21481
import Zimin.F42.Z3Tree.Checks.B17_21609
import Zimin.F42.Z3Tree.Checks.B17_21737
import Zimin.F42.Z3Tree.Checks.B17_21865
import Zimin.F42.Z3Tree.Checks.B17_21993
import Zimin.F42.Z3Tree.Checks.B17_22121
import Zimin.F42.Z3Tree.Checks.B17_22249
import Zimin.F42.Z3Tree.Checks.B17_22377
import Zimin.F42.Z3Tree.Checks.B17_22505
import Zimin.F42.Z3Tree.Checks.B17_22633
import Zimin.F42.Z3Tree.Checks.B17_22761
import Zimin.F42.Z3Tree.Checks.B17_22889
import Zimin.F42.Z3Tree.Checks.B17_23017
import Zimin.F42.Z3Tree.Checks.B17_23145
import Zimin.F42.Z3Tree.Checks.B17_23273
import Zimin.F42.Z3Tree.Checks.B17_23401
import Zimin.F42.Z3Tree.Checks.B17_23529
import Zimin.F42.Z3Tree.Checks.B17_23657
import Zimin.F42.Z3Tree.Checks.B17_23785
import Zimin.F42.Z3Tree.Checks.B17_23913
import Zimin.F42.Z3Tree.Checks.B17_24041
import Zimin.F42.Z3Tree.Checks.B17_24169
import Zimin.F42.Z3Tree.Checks.B17_24297

/-!
# Boundary and dictionary — G.SegB18_0: the check (C) and the pairs of the group SegB18_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 21353 … 24424, 2672 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB18_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B17_21353 : (List.range' 21353 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_21353.desc k)) = true := by decide +kernel
theorem cuts_B17_21481 : (List.range' 21481 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_21481.desc k)) = true := by decide +kernel
theorem cuts_B17_21609 : (List.range' 21609 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_21609.desc k)) = true := by decide +kernel
theorem cuts_B17_21737 : (List.range' 21737 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_21737.desc k)) = true := by decide +kernel
theorem cuts_B17_21865 : (List.range' 21865 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_21865.desc k)) = true := by decide +kernel
theorem cuts_B17_21993 : (List.range' 21993 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_21993.desc k)) = true := by decide +kernel
theorem cuts_B17_22121 : (List.range' 22121 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_22121.desc k)) = true := by decide +kernel
theorem cuts_B17_22249 : (List.range' 22249 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_22249.desc k)) = true := by decide +kernel
theorem cuts_B17_22377 : (List.range' 22377 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_22377.desc k)) = true := by decide +kernel
theorem cuts_B17_22505 : (List.range' 22505 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_22505.desc k)) = true := by decide +kernel
theorem cuts_B17_22633 : (List.range' 22633 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_22633.desc k)) = true := by decide +kernel
theorem cuts_B17_22761 : (List.range' 22761 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_22761.desc k)) = true := by decide +kernel
theorem cuts_B17_22889 : (List.range' 22889 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_22889.desc k)) = true := by decide +kernel
theorem cuts_B17_23017 : (List.range' 23017 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23017.desc k)) = true := by decide +kernel
theorem cuts_B17_23145 : (List.range' 23145 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23145.desc k)) = true := by decide +kernel
theorem cuts_B17_23273 : (List.range' 23273 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23273.desc k)) = true := by decide +kernel
theorem cuts_B17_23401 : (List.range' 23401 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23401.desc k)) = true := by decide +kernel
theorem cuts_B17_23529 : (List.range' 23529 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23529.desc k)) = true := by decide +kernel
theorem cuts_B17_23657 : (List.range' 23657 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23657.desc k)) = true := by decide +kernel
theorem cuts_B17_23785 : (List.range' 23785 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23785.desc k)) = true := by decide +kernel
theorem cuts_B17_23913 : (List.range' 23913 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_23913.desc k)) = true := by decide +kernel
theorem cuts_B17_24041 : (List.range' 24041 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24041.desc k)) = true := by decide +kernel
theorem cuts_B17_24169 : (List.range' 24169 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24169.desc k)) = true := by decide +kernel
theorem cuts_B17_24297 : (List.range' 24297 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_24297.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B17_21353.desc 21353 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_21481.desc 21481 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_21609.desc 21609 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_21737.desc 21737 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_21865.desc 21865 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_21993.desc 21993 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_22121.desc 22121 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_22249.desc 22249 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_22377.desc 22377 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_22505.desc 22505 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_22633.desc 22633 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_22761.desc 22761 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_22889.desc 22889 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23017.desc 23017 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23145.desc 23145 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23273.desc 23273 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23401.desc 23401 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23529.desc 23529 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23657.desc 23657 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23785.desc 23785 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_23913.desc 23913 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_24041.desc 24041 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_24169.desc 24169 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_24297.desc 24297 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 21353 24425 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_21353.desc 37411 21353 128 Z3Tree.Checks.B17_21353.chunk_checked hfree) (csem_of_cuts cuts_B17_21353))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_21481.desc 37411 21481 128 Z3Tree.Checks.B17_21481.chunk_checked hfree) (csem_of_cuts cuts_B17_21481))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_21609.desc 37411 21609 128 Z3Tree.Checks.B17_21609.chunk_checked hfree) (csem_of_cuts cuts_B17_21609))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_21737.desc 37411 21737 128 Z3Tree.Checks.B17_21737.chunk_checked hfree) (csem_of_cuts cuts_B17_21737))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_21865.desc 37411 21865 128 Z3Tree.Checks.B17_21865.chunk_checked hfree) (csem_of_cuts cuts_B17_21865))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_21993.desc 37411 21993 128 Z3Tree.Checks.B17_21993.chunk_checked hfree) (csem_of_cuts cuts_B17_21993))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_22121.desc 37411 22121 128 Z3Tree.Checks.B17_22121.chunk_checked hfree) (csem_of_cuts cuts_B17_22121))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_22249.desc 37411 22249 128 Z3Tree.Checks.B17_22249.chunk_checked hfree) (csem_of_cuts cuts_B17_22249))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_22377.desc 37411 22377 128 Z3Tree.Checks.B17_22377.chunk_checked hfree) (csem_of_cuts cuts_B17_22377))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_22505.desc 37411 22505 128 Z3Tree.Checks.B17_22505.chunk_checked hfree) (csem_of_cuts cuts_B17_22505))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_22633.desc 37411 22633 128 Z3Tree.Checks.B17_22633.chunk_checked hfree) (csem_of_cuts cuts_B17_22633))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_22761.desc 37411 22761 128 Z3Tree.Checks.B17_22761.chunk_checked hfree) (csem_of_cuts cuts_B17_22761))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_22889.desc 37411 22889 128 Z3Tree.Checks.B17_22889.chunk_checked hfree) (csem_of_cuts cuts_B17_22889))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23017.desc 37411 23017 128 Z3Tree.Checks.B17_23017.chunk_checked hfree) (csem_of_cuts cuts_B17_23017))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23145.desc 37411 23145 128 Z3Tree.Checks.B17_23145.chunk_checked hfree) (csem_of_cuts cuts_B17_23145))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23273.desc 37411 23273 128 Z3Tree.Checks.B17_23273.chunk_checked hfree) (csem_of_cuts cuts_B17_23273))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23401.desc 37411 23401 128 Z3Tree.Checks.B17_23401.chunk_checked hfree) (csem_of_cuts cuts_B17_23401))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23529.desc 37411 23529 128 Z3Tree.Checks.B17_23529.chunk_checked hfree) (csem_of_cuts cuts_B17_23529))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23657.desc 37411 23657 128 Z3Tree.Checks.B17_23657.chunk_checked hfree) (csem_of_cuts cuts_B17_23657))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23785.desc 37411 23785 128 Z3Tree.Checks.B17_23785.chunk_checked hfree) (csem_of_cuts cuts_B17_23785))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_23913.desc 37411 23913 128 Z3Tree.Checks.B17_23913.chunk_checked hfree) (csem_of_cuts cuts_B17_23913))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_24041.desc 37411 24041 128 Z3Tree.Checks.B17_24041.chunk_checked hfree) (csem_of_cuts cuts_B17_24041))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_24169.desc 37411 24169 128 Z3Tree.Checks.B17_24169.chunk_checked hfree) (csem_of_cuts cuts_B17_24169))
    (bsem_mk (psem_of_all Z3Tree.Checks.B17_24297.desc 37411 24297 128 Z3Tree.Checks.B17_24297.chunk_checked hfree) (csem_of_cuts cuts_B17_24297))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB18_0
