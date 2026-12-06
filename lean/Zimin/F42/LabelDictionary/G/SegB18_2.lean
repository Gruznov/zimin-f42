import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B17_27497
import Zimin.F42.Z3Tree.Checks.B17_27625
import Zimin.F42.Z3Tree.Checks.B17_27753
import Zimin.F42.Z3Tree.Checks.B17_27881
import Zimin.F42.Z3Tree.Checks.B17_28009
import Zimin.F42.Z3Tree.Checks.B17_28137
import Zimin.F42.Z3Tree.Checks.B17_28265
import Zimin.F42.Z3Tree.Checks.B17_28393
import Zimin.F42.Z3Tree.Checks.B17_28521
import Zimin.F42.Z3Tree.Checks.B17_28649
import Zimin.F42.Z3Tree.Checks.B17_28777

/-!
# Boundary and dictionary — G.SegB18_2: the check (C) and the pairs of the group SegB18_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 11
pieces, IDs 27497 … 28896, 1245 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB18_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B17_27497 : (List.range' 27497 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_27497.desc k)) = true := by decide +kernel
theorem cuts_B17_27625 : (List.range' 27625 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_27625.desc k)) = true := by decide +kernel
theorem cuts_B17_27753 : (List.range' 27753 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_27753.desc k)) = true := by decide +kernel
theorem cuts_B17_27881 : (List.range' 27881 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_27881.desc k)) = true := by decide +kernel
theorem cuts_B17_28009 : (List.range' 28009 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_28009.desc k)) = true := by decide +kernel
theorem cuts_B17_28137 : (List.range' 28137 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_28137.desc k)) = true := by decide +kernel
theorem cuts_B17_28265 : (List.range' 28265 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_28265.desc k)) = true := by decide +kernel
theorem cuts_B17_28393 : (List.range' 28393 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_28393.desc k)) = true := by decide +kernel
theorem cuts_B17_28521 : (List.range' 28521 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_28521.desc k)) = true := by decide +kernel
theorem cuts_B17_28649 : (List.range' 28649 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_28649.desc k)) = true := by decide +kernel
theorem cuts_B17_28777 : (List.range' 28777 120).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B17_28777.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B17_27497.desc 27497 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_27625.desc 27625 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_27753.desc 27753 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_27881.desc 27881 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_28009.desc 28009 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_28137.desc 28137 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_28265.desc 28265 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_28393.desc 28393 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_28521.desc 28521 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_28649.desc 28649 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B17_28777.desc 28777 120))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 27497 28897 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_27497.desc 37411 27497 128 Z3Tree.Checks.B17_27497.chunk_checked hfree) (csem_of_cuts cuts_B17_27497))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_27625.desc 37411 27625 128 Z3Tree.Checks.B17_27625.chunk_checked hfree) (csem_of_cuts cuts_B17_27625))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_27753.desc 37411 27753 128 Z3Tree.Checks.B17_27753.chunk_checked hfree) (csem_of_cuts cuts_B17_27753))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_27881.desc 37411 27881 128 Z3Tree.Checks.B17_27881.chunk_checked hfree) (csem_of_cuts cuts_B17_27881))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_28009.desc 37411 28009 128 Z3Tree.Checks.B17_28009.chunk_checked hfree) (csem_of_cuts cuts_B17_28009))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_28137.desc 37411 28137 128 Z3Tree.Checks.B17_28137.chunk_checked hfree) (csem_of_cuts cuts_B17_28137))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_28265.desc 37411 28265 128 Z3Tree.Checks.B17_28265.chunk_checked hfree) (csem_of_cuts cuts_B17_28265))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_28393.desc 37411 28393 128 Z3Tree.Checks.B17_28393.chunk_checked hfree) (csem_of_cuts cuts_B17_28393))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_28521.desc 37411 28521 128 Z3Tree.Checks.B17_28521.chunk_checked hfree) (csem_of_cuts cuts_B17_28521))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B17_28649.desc 37411 28649 128 Z3Tree.Checks.B17_28649.chunk_checked hfree) (csem_of_cuts cuts_B17_28649))
    (bsem_mk (psem_of_all Z3Tree.Checks.B17_28777.desc 37411 28777 120 Z3Tree.Checks.B17_28777.chunk_checked hfree) (csem_of_cuts cuts_B17_28777)))))))))))
end Zimin.F42.LabelDictionary.G.SegB18_2
