import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B24_73927
import Zimin.F42.Z3Tree.Checks.B24_73959
import Zimin.F42.Z3Tree.Checks.B24_73991
import Zimin.F42.Z3Tree.Checks.B24_74023
import Zimin.F42.Z3Tree.Checks.B24_74055
import Zimin.F42.Z3Tree.Checks.B24_74087
import Zimin.F42.Z3Tree.Checks.B24_74119
import Zimin.F42.Z3Tree.Checks.B24_74151
import Zimin.F42.Z3Tree.Checks.B24_74183
import Zimin.F42.Z3Tree.Checks.B24_74215
import Zimin.F42.Z3Tree.Checks.B24_74247
import Zimin.F42.Z3Tree.Checks.B24_74279
import Zimin.F42.Z3Tree.Checks.B24_74311
import Zimin.F42.Z3Tree.Checks.B24_74343
import Zimin.F42.Z3Tree.Checks.B24_74375
import Zimin.F42.Z3Tree.Checks.B24_74407
import Zimin.F42.Z3Tree.Checks.B24_74439
import Zimin.F42.Z3Tree.Checks.B24_74471
import Zimin.F42.Z3Tree.Checks.B24_74503
import Zimin.F42.Z3Tree.Checks.B24_74535
import Zimin.F42.Z3Tree.Checks.B24_74567
import Zimin.F42.Z3Tree.Checks.B24_74599
import Zimin.F42.Z3Tree.Checks.B24_74631
import Zimin.F42.Z3Tree.Checks.B24_74663

/-!
# Boundary and dictionary — G.SegB25_2: the check (C) and the pairs of the group SegB25_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 73927 … 74694, 1108 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB25_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B24_73927 : (List.range' 73927 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73927.desc k)) = true := by decide +kernel
theorem cuts_B24_73959 : (List.range' 73959 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73959.desc k)) = true := by decide +kernel
theorem cuts_B24_73991 : (List.range' 73991 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73991.desc k)) = true := by decide +kernel
theorem cuts_B24_74023 : (List.range' 74023 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74023.desc k)) = true := by decide +kernel
theorem cuts_B24_74055 : (List.range' 74055 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74055.desc k)) = true := by decide +kernel
theorem cuts_B24_74087 : (List.range' 74087 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74087.desc k)) = true := by decide +kernel
theorem cuts_B24_74119 : (List.range' 74119 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74119.desc k)) = true := by decide +kernel
theorem cuts_B24_74151 : (List.range' 74151 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74151.desc k)) = true := by decide +kernel
theorem cuts_B24_74183 : (List.range' 74183 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74183.desc k)) = true := by decide +kernel
theorem cuts_B24_74215 : (List.range' 74215 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74215.desc k)) = true := by decide +kernel
theorem cuts_B24_74247 : (List.range' 74247 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74247.desc k)) = true := by decide +kernel
theorem cuts_B24_74279 : (List.range' 74279 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74279.desc k)) = true := by decide +kernel
theorem cuts_B24_74311 : (List.range' 74311 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74311.desc k)) = true := by decide +kernel
theorem cuts_B24_74343 : (List.range' 74343 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74343.desc k)) = true := by decide +kernel
theorem cuts_B24_74375 : (List.range' 74375 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74375.desc k)) = true := by decide +kernel
theorem cuts_B24_74407 : (List.range' 74407 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74407.desc k)) = true := by decide +kernel
theorem cuts_B24_74439 : (List.range' 74439 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74439.desc k)) = true := by decide +kernel
theorem cuts_B24_74471 : (List.range' 74471 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74471.desc k)) = true := by decide +kernel
theorem cuts_B24_74503 : (List.range' 74503 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74503.desc k)) = true := by decide +kernel
theorem cuts_B24_74535 : (List.range' 74535 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74535.desc k)) = true := by decide +kernel
theorem cuts_B24_74567 : (List.range' 74567 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74567.desc k)) = true := by decide +kernel
theorem cuts_B24_74599 : (List.range' 74599 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74599.desc k)) = true := by decide +kernel
theorem cuts_B24_74631 : (List.range' 74631 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74631.desc k)) = true := by decide +kernel
theorem cuts_B24_74663 : (List.range' 74663 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_74663.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B24_73927.desc 73927 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73959.desc 73959 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73991.desc 73991 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74023.desc 74023 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74055.desc 74055 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74087.desc 74087 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74119.desc 74119 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74151.desc 74151 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74183.desc 74183 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74215.desc 74215 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74247.desc 74247 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74279.desc 74279 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74311.desc 74311 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74343.desc 74343 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74375.desc 74375 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74407.desc 74407 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74439.desc 74439 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74471.desc 74471 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74503.desc 74503 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74535.desc 74535 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74567.desc 74567 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74599.desc 74599 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74631.desc 74631 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_74663.desc 74663 32)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 73927 74695 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73927.desc 76469 73927 32 Z3Tree.Checks.B24_73927.chunk_checked hfree) (csem_of_cuts cuts_B24_73927))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73959.desc 76469 73959 32 Z3Tree.Checks.B24_73959.chunk_checked hfree) (csem_of_cuts cuts_B24_73959))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73991.desc 76469 73991 32 Z3Tree.Checks.B24_73991.chunk_checked hfree) (csem_of_cuts cuts_B24_73991))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74023.desc 76469 74023 32 Z3Tree.Checks.B24_74023.chunk_checked hfree) (csem_of_cuts cuts_B24_74023))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74055.desc 76469 74055 32 Z3Tree.Checks.B24_74055.chunk_checked hfree) (csem_of_cuts cuts_B24_74055))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74087.desc 76469 74087 32 Z3Tree.Checks.B24_74087.chunk_checked hfree) (csem_of_cuts cuts_B24_74087))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74119.desc 76469 74119 32 Z3Tree.Checks.B24_74119.chunk_checked hfree) (csem_of_cuts cuts_B24_74119))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74151.desc 76469 74151 32 Z3Tree.Checks.B24_74151.chunk_checked hfree) (csem_of_cuts cuts_B24_74151))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74183.desc 76469 74183 32 Z3Tree.Checks.B24_74183.chunk_checked hfree) (csem_of_cuts cuts_B24_74183))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74215.desc 76469 74215 32 Z3Tree.Checks.B24_74215.chunk_checked hfree) (csem_of_cuts cuts_B24_74215))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74247.desc 76469 74247 32 Z3Tree.Checks.B24_74247.chunk_checked hfree) (csem_of_cuts cuts_B24_74247))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74279.desc 76469 74279 32 Z3Tree.Checks.B24_74279.chunk_checked hfree) (csem_of_cuts cuts_B24_74279))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74311.desc 76469 74311 32 Z3Tree.Checks.B24_74311.chunk_checked hfree) (csem_of_cuts cuts_B24_74311))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74343.desc 76469 74343 32 Z3Tree.Checks.B24_74343.chunk_checked hfree) (csem_of_cuts cuts_B24_74343))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74375.desc 76469 74375 32 Z3Tree.Checks.B24_74375.chunk_checked hfree) (csem_of_cuts cuts_B24_74375))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74407.desc 76469 74407 32 Z3Tree.Checks.B24_74407.chunk_checked hfree) (csem_of_cuts cuts_B24_74407))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74439.desc 76469 74439 32 Z3Tree.Checks.B24_74439.chunk_checked hfree) (csem_of_cuts cuts_B24_74439))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74471.desc 76469 74471 32 Z3Tree.Checks.B24_74471.chunk_checked hfree) (csem_of_cuts cuts_B24_74471))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74503.desc 76469 74503 32 Z3Tree.Checks.B24_74503.chunk_checked hfree) (csem_of_cuts cuts_B24_74503))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74535.desc 76469 74535 32 Z3Tree.Checks.B24_74535.chunk_checked hfree) (csem_of_cuts cuts_B24_74535))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74567.desc 76469 74567 32 Z3Tree.Checks.B24_74567.chunk_checked hfree) (csem_of_cuts cuts_B24_74567))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74599.desc 76469 74599 32 Z3Tree.Checks.B24_74599.chunk_checked hfree) (csem_of_cuts cuts_B24_74599))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_74631.desc 76469 74631 32 Z3Tree.Checks.B24_74631.chunk_checked hfree) (csem_of_cuts cuts_B24_74631))
    (bsem_mk (psem_of_all Z3Tree.Checks.B24_74663.desc 76469 74663 32 Z3Tree.Checks.B24_74663.chunk_checked hfree) (csem_of_cuts cuts_B24_74663))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB25_2
