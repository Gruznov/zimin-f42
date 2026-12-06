import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B20_49363
import Zimin.F42.Z3Tree.Checks.B20_49427
import Zimin.F42.Z3Tree.Checks.B20_49491
import Zimin.F42.Z3Tree.Checks.B20_49555
import Zimin.F42.Z3Tree.Checks.B20_49619
import Zimin.F42.Z3Tree.Checks.B20_49683
import Zimin.F42.Z3Tree.Checks.B20_49747
import Zimin.F42.Z3Tree.Checks.B20_49811
import Zimin.F42.Z3Tree.Checks.B20_49875
import Zimin.F42.Z3Tree.Checks.B20_49939
import Zimin.F42.Z3Tree.Checks.B20_50003
import Zimin.F42.Z3Tree.Checks.B20_50067
import Zimin.F42.Z3Tree.Checks.B20_50131
import Zimin.F42.Z3Tree.Checks.B20_50195
import Zimin.F42.Z3Tree.Checks.B20_50259
import Zimin.F42.Z3Tree.Checks.B20_50323
import Zimin.F42.Z3Tree.Checks.B20_50387
import Zimin.F42.Z3Tree.Checks.B20_50451
import Zimin.F42.Z3Tree.Checks.B20_50515
import Zimin.F42.Z3Tree.Checks.B20_50579
import Zimin.F42.Z3Tree.Checks.B20_50643
import Zimin.F42.Z3Tree.Checks.B20_50707
import Zimin.F42.Z3Tree.Checks.B20_50771
import Zimin.F42.Z3Tree.Checks.B20_50835

/-!
# Boundary and dictionary — G.SegB21_2: the check (C) and the pairs of the group SegB21_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 49363 … 50898, 1745 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB21_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B20_49363 : (List.range' 49363 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49363.desc k)) = true := by decide +kernel
theorem cuts_B20_49427 : (List.range' 49427 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49427.desc k)) = true := by decide +kernel
theorem cuts_B20_49491 : (List.range' 49491 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49491.desc k)) = true := by decide +kernel
theorem cuts_B20_49555 : (List.range' 49555 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49555.desc k)) = true := by decide +kernel
theorem cuts_B20_49619 : (List.range' 49619 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49619.desc k)) = true := by decide +kernel
theorem cuts_B20_49683 : (List.range' 49683 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49683.desc k)) = true := by decide +kernel
theorem cuts_B20_49747 : (List.range' 49747 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49747.desc k)) = true := by decide +kernel
theorem cuts_B20_49811 : (List.range' 49811 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49811.desc k)) = true := by decide +kernel
theorem cuts_B20_49875 : (List.range' 49875 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49875.desc k)) = true := by decide +kernel
theorem cuts_B20_49939 : (List.range' 49939 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49939.desc k)) = true := by decide +kernel
theorem cuts_B20_50003 : (List.range' 50003 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50003.desc k)) = true := by decide +kernel
theorem cuts_B20_50067 : (List.range' 50067 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50067.desc k)) = true := by decide +kernel
theorem cuts_B20_50131 : (List.range' 50131 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50131.desc k)) = true := by decide +kernel
theorem cuts_B20_50195 : (List.range' 50195 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50195.desc k)) = true := by decide +kernel
theorem cuts_B20_50259 : (List.range' 50259 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50259.desc k)) = true := by decide +kernel
theorem cuts_B20_50323 : (List.range' 50323 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50323.desc k)) = true := by decide +kernel
theorem cuts_B20_50387 : (List.range' 50387 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50387.desc k)) = true := by decide +kernel
theorem cuts_B20_50451 : (List.range' 50451 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50451.desc k)) = true := by decide +kernel
theorem cuts_B20_50515 : (List.range' 50515 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50515.desc k)) = true := by decide +kernel
theorem cuts_B20_50579 : (List.range' 50579 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50579.desc k)) = true := by decide +kernel
theorem cuts_B20_50643 : (List.range' 50643 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50643.desc k)) = true := by decide +kernel
theorem cuts_B20_50707 : (List.range' 50707 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50707.desc k)) = true := by decide +kernel
theorem cuts_B20_50771 : (List.range' 50771 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50771.desc k)) = true := by decide +kernel
theorem cuts_B20_50835 : (List.range' 50835 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50835.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B20_49363.desc 49363 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49427.desc 49427 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49491.desc 49491 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49555.desc 49555 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49619.desc 49619 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49683.desc 49683 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49747.desc 49747 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49811.desc 49811 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49875.desc 49875 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49939.desc 49939 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50003.desc 50003 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50067.desc 50067 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50131.desc 50131 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50195.desc 50195 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50259.desc 50259 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50323.desc 50323 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50387.desc 50387 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50451.desc 50451 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50515.desc 50515 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50579.desc 50579 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50643.desc 50643 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50707.desc 50707 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50771.desc 50771 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50835.desc 50835 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 49363 50899 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49363.desc 62275 49363 64 Z3Tree.Checks.B20_49363.chunk_checked hfree) (csem_of_cuts cuts_B20_49363))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49427.desc 62275 49427 64 Z3Tree.Checks.B20_49427.chunk_checked hfree) (csem_of_cuts cuts_B20_49427))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49491.desc 62275 49491 64 Z3Tree.Checks.B20_49491.chunk_checked hfree) (csem_of_cuts cuts_B20_49491))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49555.desc 62275 49555 64 Z3Tree.Checks.B20_49555.chunk_checked hfree) (csem_of_cuts cuts_B20_49555))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49619.desc 62275 49619 64 Z3Tree.Checks.B20_49619.chunk_checked hfree) (csem_of_cuts cuts_B20_49619))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49683.desc 62275 49683 64 Z3Tree.Checks.B20_49683.chunk_checked hfree) (csem_of_cuts cuts_B20_49683))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49747.desc 62275 49747 64 Z3Tree.Checks.B20_49747.chunk_checked hfree) (csem_of_cuts cuts_B20_49747))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49811.desc 62275 49811 64 Z3Tree.Checks.B20_49811.chunk_checked hfree) (csem_of_cuts cuts_B20_49811))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49875.desc 62275 49875 64 Z3Tree.Checks.B20_49875.chunk_checked hfree) (csem_of_cuts cuts_B20_49875))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49939.desc 62275 49939 64 Z3Tree.Checks.B20_49939.chunk_checked hfree) (csem_of_cuts cuts_B20_49939))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50003.desc 62275 50003 64 Z3Tree.Checks.B20_50003.chunk_checked hfree) (csem_of_cuts cuts_B20_50003))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50067.desc 62275 50067 64 Z3Tree.Checks.B20_50067.chunk_checked hfree) (csem_of_cuts cuts_B20_50067))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50131.desc 62275 50131 64 Z3Tree.Checks.B20_50131.chunk_checked hfree) (csem_of_cuts cuts_B20_50131))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50195.desc 62275 50195 64 Z3Tree.Checks.B20_50195.chunk_checked hfree) (csem_of_cuts cuts_B20_50195))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50259.desc 62275 50259 64 Z3Tree.Checks.B20_50259.chunk_checked hfree) (csem_of_cuts cuts_B20_50259))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50323.desc 62275 50323 64 Z3Tree.Checks.B20_50323.chunk_checked hfree) (csem_of_cuts cuts_B20_50323))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50387.desc 62275 50387 64 Z3Tree.Checks.B20_50387.chunk_checked hfree) (csem_of_cuts cuts_B20_50387))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50451.desc 62275 50451 64 Z3Tree.Checks.B20_50451.chunk_checked hfree) (csem_of_cuts cuts_B20_50451))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50515.desc 62275 50515 64 Z3Tree.Checks.B20_50515.chunk_checked hfree) (csem_of_cuts cuts_B20_50515))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50579.desc 62275 50579 64 Z3Tree.Checks.B20_50579.chunk_checked hfree) (csem_of_cuts cuts_B20_50579))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50643.desc 62275 50643 64 Z3Tree.Checks.B20_50643.chunk_checked hfree) (csem_of_cuts cuts_B20_50643))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50707.desc 62275 50707 64 Z3Tree.Checks.B20_50707.chunk_checked hfree) (csem_of_cuts cuts_B20_50707))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50771.desc 62275 50771 64 Z3Tree.Checks.B20_50771.chunk_checked hfree) (csem_of_cuts cuts_B20_50771))
    (bsem_mk (psem_of_all Z3Tree.Checks.B20_50835.desc 62275 50835 64 Z3Tree.Checks.B20_50835.chunk_checked hfree) (csem_of_cuts cuts_B20_50835))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB21_2
