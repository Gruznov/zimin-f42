import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B25_75805
import Zimin.F42.Z3Tree.Checks.B25_75837
import Zimin.F42.Z3Tree.Checks.B25_75869
import Zimin.F42.Z3Tree.Checks.B25_75901
import Zimin.F42.Z3Tree.Checks.B25_75933
import Zimin.F42.Z3Tree.Checks.B25_75965
import Zimin.F42.Z3Tree.Checks.B25_75997
import Zimin.F42.Z3Tree.Checks.B25_76029
import Zimin.F42.Z3Tree.Checks.B25_76061
import Zimin.F42.Z3Tree.Checks.B25_76093
import Zimin.F42.Z3Tree.Checks.B25_76125
import Zimin.F42.Z3Tree.Checks.B25_76157
import Zimin.F42.Z3Tree.Checks.B25_76189
import Zimin.F42.Z3Tree.Checks.B25_76221
import Zimin.F42.Z3Tree.Checks.B25_76253
import Zimin.F42.Z3Tree.Checks.B25_76285
import Zimin.F42.Z3Tree.Checks.B25_76317
import Zimin.F42.Z3Tree.Checks.B25_76349
import Zimin.F42.Z3Tree.Checks.B25_76381
import Zimin.F42.Z3Tree.Checks.B25_76413
import Zimin.F42.Z3Tree.Checks.B25_76445

/-!
# Boundary and dictionary — G.SegB26_1: the check (C) and the pairs of the group SegB26_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 21
pieces, IDs 75805 … 76468, 1035 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB26_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B25_75805 : (List.range' 75805 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75805.desc k)) = true := by decide +kernel
theorem cuts_B25_75837 : (List.range' 75837 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75837.desc k)) = true := by decide +kernel
theorem cuts_B25_75869 : (List.range' 75869 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75869.desc k)) = true := by decide +kernel
theorem cuts_B25_75901 : (List.range' 75901 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75901.desc k)) = true := by decide +kernel
theorem cuts_B25_75933 : (List.range' 75933 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75933.desc k)) = true := by decide +kernel
theorem cuts_B25_75965 : (List.range' 75965 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75965.desc k)) = true := by decide +kernel
theorem cuts_B25_75997 : (List.range' 75997 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_75997.desc k)) = true := by decide +kernel
theorem cuts_B25_76029 : (List.range' 76029 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76029.desc k)) = true := by decide +kernel
theorem cuts_B25_76061 : (List.range' 76061 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76061.desc k)) = true := by decide +kernel
theorem cuts_B25_76093 : (List.range' 76093 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76093.desc k)) = true := by decide +kernel
theorem cuts_B25_76125 : (List.range' 76125 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76125.desc k)) = true := by decide +kernel
theorem cuts_B25_76157 : (List.range' 76157 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76157.desc k)) = true := by decide +kernel
theorem cuts_B25_76189 : (List.range' 76189 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76189.desc k)) = true := by decide +kernel
theorem cuts_B25_76221 : (List.range' 76221 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76221.desc k)) = true := by decide +kernel
theorem cuts_B25_76253 : (List.range' 76253 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76253.desc k)) = true := by decide +kernel
theorem cuts_B25_76285 : (List.range' 76285 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76285.desc k)) = true := by decide +kernel
theorem cuts_B25_76317 : (List.range' 76317 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76317.desc k)) = true := by decide +kernel
theorem cuts_B25_76349 : (List.range' 76349 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76349.desc k)) = true := by decide +kernel
theorem cuts_B25_76381 : (List.range' 76381 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76381.desc k)) = true := by decide +kernel
theorem cuts_B25_76413 : (List.range' 76413 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76413.desc k)) = true := by decide +kernel
theorem cuts_B25_76445 : (List.range' 76445 24).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B25_76445.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B25_75805.desc 75805 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75837.desc 75837 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75869.desc 75869 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75901.desc 75901 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75933.desc 75933 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75965.desc 75965 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_75997.desc 75997 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76029.desc 76029 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76061.desc 76061 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76093.desc 76093 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76125.desc 76125 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76157.desc 76157 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76189.desc 76189 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76221.desc 76221 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76253.desc 76253 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76285.desc 76285 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76317.desc 76317 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76349.desc 76349 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76381.desc 76381 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76413.desc 76413 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B25_76445.desc 76445 24))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 75805 76469 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75805.desc 77109 75805 32 Z3Tree.Checks.B25_75805.chunk_checked hfree) (csem_of_cuts cuts_B25_75805))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75837.desc 77109 75837 32 Z3Tree.Checks.B25_75837.chunk_checked hfree) (csem_of_cuts cuts_B25_75837))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75869.desc 77109 75869 32 Z3Tree.Checks.B25_75869.chunk_checked hfree) (csem_of_cuts cuts_B25_75869))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75901.desc 77109 75901 32 Z3Tree.Checks.B25_75901.chunk_checked hfree) (csem_of_cuts cuts_B25_75901))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75933.desc 77109 75933 32 Z3Tree.Checks.B25_75933.chunk_checked hfree) (csem_of_cuts cuts_B25_75933))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75965.desc 77109 75965 32 Z3Tree.Checks.B25_75965.chunk_checked hfree) (csem_of_cuts cuts_B25_75965))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_75997.desc 77109 75997 32 Z3Tree.Checks.B25_75997.chunk_checked hfree) (csem_of_cuts cuts_B25_75997))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76029.desc 77109 76029 32 Z3Tree.Checks.B25_76029.chunk_checked hfree) (csem_of_cuts cuts_B25_76029))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76061.desc 77109 76061 32 Z3Tree.Checks.B25_76061.chunk_checked hfree) (csem_of_cuts cuts_B25_76061))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76093.desc 77109 76093 32 Z3Tree.Checks.B25_76093.chunk_checked hfree) (csem_of_cuts cuts_B25_76093))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76125.desc 77109 76125 32 Z3Tree.Checks.B25_76125.chunk_checked hfree) (csem_of_cuts cuts_B25_76125))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76157.desc 77109 76157 32 Z3Tree.Checks.B25_76157.chunk_checked hfree) (csem_of_cuts cuts_B25_76157))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76189.desc 77109 76189 32 Z3Tree.Checks.B25_76189.chunk_checked hfree) (csem_of_cuts cuts_B25_76189))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76221.desc 77109 76221 32 Z3Tree.Checks.B25_76221.chunk_checked hfree) (csem_of_cuts cuts_B25_76221))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76253.desc 77109 76253 32 Z3Tree.Checks.B25_76253.chunk_checked hfree) (csem_of_cuts cuts_B25_76253))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76285.desc 77109 76285 32 Z3Tree.Checks.B25_76285.chunk_checked hfree) (csem_of_cuts cuts_B25_76285))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76317.desc 77109 76317 32 Z3Tree.Checks.B25_76317.chunk_checked hfree) (csem_of_cuts cuts_B25_76317))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76349.desc 77109 76349 32 Z3Tree.Checks.B25_76349.chunk_checked hfree) (csem_of_cuts cuts_B25_76349))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76381.desc 77109 76381 32 Z3Tree.Checks.B25_76381.chunk_checked hfree) (csem_of_cuts cuts_B25_76381))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B25_76413.desc 77109 76413 32 Z3Tree.Checks.B25_76413.chunk_checked hfree) (csem_of_cuts cuts_B25_76413))
    (bsem_mk (psem_of_all Z3Tree.Checks.B25_76445.desc 77109 76445 24 Z3Tree.Checks.B25_76445.chunk_checked hfree) (csem_of_cuts cuts_B25_76445)))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB26_1
