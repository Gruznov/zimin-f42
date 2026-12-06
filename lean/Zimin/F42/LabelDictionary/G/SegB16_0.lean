import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Full.Checks.Branch16
import Zimin.F42.Z3Tree.Checks.B15_10391
import Zimin.F42.Z3Tree.Checks.B15_10519
import Zimin.F42.Z3Tree.Checks.B15_10647
import Zimin.F42.Z3Tree.Checks.B15_10775
import Zimin.F42.Z3Tree.Checks.B15_10903
import Zimin.F42.Z3Tree.Checks.B15_11031
import Zimin.F42.Z3Tree.Checks.B15_11159
import Zimin.F42.Z3Tree.Checks.B15_11287
import Zimin.F42.Z3Tree.Checks.B15_11415
import Zimin.F42.Z3Tree.Checks.B15_11543
import Zimin.F42.Z3Tree.Checks.B15_11671
import Zimin.F42.Z3Tree.Checks.B15_11799
import Zimin.F42.Z3Tree.Checks.B15_11927
import Zimin.F42.Z3Tree.Checks.B15_12055
import Zimin.F42.Z3Tree.Checks.B15_12183
import Zimin.F42.Z3Tree.Checks.B15_12311
import Zimin.F42.Z3Tree.Checks.B15_12439
import Zimin.F42.Z3Tree.Checks.B15_12567
import Zimin.F42.Z3Tree.Checks.B15_12695
import Zimin.F42.Z3Tree.Checks.B15_12823
import Zimin.F42.Z3Tree.Checks.B15_12951
import Zimin.F42.Z3Tree.Checks.B15_13079
import Zimin.F42.Z3Tree.Checks.B15_13207
import Zimin.F42.Z3Tree.Checks.B15_13335

/-!
# Boundary and dictionary — G.SegB16_0: the check (C) and the pairs of the group SegB16_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. The
check module `Branch16` enters through `psem_of_brOkKN`. 25 pieces, IDs 10263 … 13462, 2287 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB16_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_Branch16 : (List.range' 10263 128).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_B15_10391 : (List.range' 10391 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_10391.desc k)) = true := by decide +kernel
theorem cuts_B15_10519 : (List.range' 10519 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_10519.desc k)) = true := by decide +kernel
theorem cuts_B15_10647 : (List.range' 10647 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_10647.desc k)) = true := by decide +kernel
theorem cuts_B15_10775 : (List.range' 10775 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_10775.desc k)) = true := by decide +kernel
theorem cuts_B15_10903 : (List.range' 10903 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_10903.desc k)) = true := by decide +kernel
theorem cuts_B15_11031 : (List.range' 11031 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11031.desc k)) = true := by decide +kernel
theorem cuts_B15_11159 : (List.range' 11159 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11159.desc k)) = true := by decide +kernel
theorem cuts_B15_11287 : (List.range' 11287 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11287.desc k)) = true := by decide +kernel
theorem cuts_B15_11415 : (List.range' 11415 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11415.desc k)) = true := by decide +kernel
theorem cuts_B15_11543 : (List.range' 11543 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11543.desc k)) = true := by decide +kernel
theorem cuts_B15_11671 : (List.range' 11671 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11671.desc k)) = true := by decide +kernel
theorem cuts_B15_11799 : (List.range' 11799 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11799.desc k)) = true := by decide +kernel
theorem cuts_B15_11927 : (List.range' 11927 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_11927.desc k)) = true := by decide +kernel
theorem cuts_B15_12055 : (List.range' 12055 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12055.desc k)) = true := by decide +kernel
theorem cuts_B15_12183 : (List.range' 12183 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12183.desc k)) = true := by decide +kernel
theorem cuts_B15_12311 : (List.range' 12311 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12311.desc k)) = true := by decide +kernel
theorem cuts_B15_12439 : (List.range' 12439 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12439.desc k)) = true := by decide +kernel
theorem cuts_B15_12567 : (List.range' 12567 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12567.desc k)) = true := by decide +kernel
theorem cuts_B15_12695 : (List.range' 12695 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12695.desc k)) = true := by decide +kernel
theorem cuts_B15_12823 : (List.range' 12823 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12823.desc k)) = true := by decide +kernel
theorem cuts_B15_12951 : (List.range' 12951 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_12951.desc k)) = true := by decide +kernel
theorem cuts_B15_13079 : (List.range' 13079 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13079.desc k)) = true := by decide +kernel
theorem cuts_B15_13207 : (List.range' 13207 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13207.desc k)) = true := by decide +kernel
theorem cuts_B15_13335 : (List.range' 13335 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13335.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 br3N 10263 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_10391.desc 10391 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_10519.desc 10519 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_10647.desc 10647 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_10775.desc 10775 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_10903.desc 10903 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11031.desc 11031 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11159.desc 11159 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11287.desc 11287 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11415.desc 11415 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11543.desc 11543 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11671.desc 11671 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11799.desc 11799 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_11927.desc 11927 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12055.desc 12055 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12183.desc 12183 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12311.desc 12311 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12439.desc 12439 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12567.desc 12567 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12695.desc 12695 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12823.desc 12823 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_12951.desc 12951 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_13079.desc 13079 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_13207.desc 13207 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_13335.desc 13335 128))))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 10263 13463 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 21353 10263 128 Z3Full.Checks.Branch16.chunk_checked hfree) (csem_of_cuts cuts_Branch16))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_10391.desc 21353 10391 128 Z3Tree.Checks.B15_10391.chunk_checked hfree) (csem_of_cuts cuts_B15_10391))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_10519.desc 21353 10519 128 Z3Tree.Checks.B15_10519.chunk_checked hfree) (csem_of_cuts cuts_B15_10519))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_10647.desc 21353 10647 128 Z3Tree.Checks.B15_10647.chunk_checked hfree) (csem_of_cuts cuts_B15_10647))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_10775.desc 21353 10775 128 Z3Tree.Checks.B15_10775.chunk_checked hfree) (csem_of_cuts cuts_B15_10775))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_10903.desc 21353 10903 128 Z3Tree.Checks.B15_10903.chunk_checked hfree) (csem_of_cuts cuts_B15_10903))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11031.desc 21353 11031 128 Z3Tree.Checks.B15_11031.chunk_checked hfree) (csem_of_cuts cuts_B15_11031))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11159.desc 21353 11159 128 Z3Tree.Checks.B15_11159.chunk_checked hfree) (csem_of_cuts cuts_B15_11159))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11287.desc 21353 11287 128 Z3Tree.Checks.B15_11287.chunk_checked hfree) (csem_of_cuts cuts_B15_11287))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11415.desc 21353 11415 128 Z3Tree.Checks.B15_11415.chunk_checked hfree) (csem_of_cuts cuts_B15_11415))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11543.desc 21353 11543 128 Z3Tree.Checks.B15_11543.chunk_checked hfree) (csem_of_cuts cuts_B15_11543))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11671.desc 21353 11671 128 Z3Tree.Checks.B15_11671.chunk_checked hfree) (csem_of_cuts cuts_B15_11671))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11799.desc 21353 11799 128 Z3Tree.Checks.B15_11799.chunk_checked hfree) (csem_of_cuts cuts_B15_11799))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_11927.desc 21353 11927 128 Z3Tree.Checks.B15_11927.chunk_checked hfree) (csem_of_cuts cuts_B15_11927))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12055.desc 21353 12055 128 Z3Tree.Checks.B15_12055.chunk_checked hfree) (csem_of_cuts cuts_B15_12055))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12183.desc 21353 12183 128 Z3Tree.Checks.B15_12183.chunk_checked hfree) (csem_of_cuts cuts_B15_12183))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12311.desc 21353 12311 128 Z3Tree.Checks.B15_12311.chunk_checked hfree) (csem_of_cuts cuts_B15_12311))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12439.desc 21353 12439 128 Z3Tree.Checks.B15_12439.chunk_checked hfree) (csem_of_cuts cuts_B15_12439))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12567.desc 21353 12567 128 Z3Tree.Checks.B15_12567.chunk_checked hfree) (csem_of_cuts cuts_B15_12567))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12695.desc 21353 12695 128 Z3Tree.Checks.B15_12695.chunk_checked hfree) (csem_of_cuts cuts_B15_12695))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12823.desc 21353 12823 128 Z3Tree.Checks.B15_12823.chunk_checked hfree) (csem_of_cuts cuts_B15_12823))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_12951.desc 21353 12951 128 Z3Tree.Checks.B15_12951.chunk_checked hfree) (csem_of_cuts cuts_B15_12951))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_13079.desc 21353 13079 128 Z3Tree.Checks.B15_13079.chunk_checked hfree) (csem_of_cuts cuts_B15_13079))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_13207.desc 21353 13207 128 Z3Tree.Checks.B15_13207.chunk_checked hfree) (csem_of_cuts cuts_B15_13207))
    (bsem_mk (psem_of_all Z3Tree.Checks.B15_13335.desc 21353 13335 128 Z3Tree.Checks.B15_13335.chunk_checked hfree) (csem_of_cuts cuts_B15_13335)))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB16_0
