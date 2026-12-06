import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3FullCover.Checks.Br28R_0
import Zimin.F42.Z3FullCover.Checks.Br28R_1
import Zimin.F42.Z3FullCover.Checks.Br28R_2
import Zimin.F42.Z3FullCover.Checks.Br28R_3
import Zimin.F42.Z3Tree.Checks.B27_77141
import Zimin.F42.Z3Tree.Checks.B27_77157
import Zimin.F42.Z3Tree.Checks.B27_77173
import Zimin.F42.Z3Tree.Checks.B27_77189
import Zimin.F42.Z3Tree.Checks.B27_77205
import Zimin.F42.Z3Tree.Checks.B27_77221
import Zimin.F42.Z3Tree.Checks.B27_77237
import Zimin.F42.Z3Tree.Checks.B27_77253
import Zimin.F42.Z3Tree.Checks.B27_77269
import Zimin.F42.Z3Tree.Checks.B27_77285
import Zimin.F42.Z3Tree.Checks.B27_77301
import Zimin.F42.Z3Tree.Checks.B27_77317

/-!
# Boundary and dictionary — G.SegB28_0: the check (C) and the pairs of the group SegB28_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. The
check modules `Br28R_0`, `Br28R_1`, `Br28R_2`, `Br28R_3` enter through `psem_of_brOkKN`. 16 pieces, IDs 77109 … 77332,
400 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB28_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_Br28R_0 : (List.range' 77109 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_Br28R_1 : (List.range' 77117 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_Br28R_2 : (List.range' 77125 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_Br28R_3 : (List.range' 77133 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_B27_77141 : (List.range' 77141 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77141.desc k)) = true := by decide +kernel
theorem cuts_B27_77157 : (List.range' 77157 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77157.desc k)) = true := by decide +kernel
theorem cuts_B27_77173 : (List.range' 77173 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77173.desc k)) = true := by decide +kernel
theorem cuts_B27_77189 : (List.range' 77189 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77189.desc k)) = true := by decide +kernel
theorem cuts_B27_77205 : (List.range' 77205 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77205.desc k)) = true := by decide +kernel
theorem cuts_B27_77221 : (List.range' 77221 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77221.desc k)) = true := by decide +kernel
theorem cuts_B27_77237 : (List.range' 77237 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77237.desc k)) = true := by decide +kernel
theorem cuts_B27_77253 : (List.range' 77253 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77253.desc k)) = true := by decide +kernel
theorem cuts_B27_77269 : (List.range' 77269 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77269.desc k)) = true := by decide +kernel
theorem cuts_B27_77285 : (List.range' 77285 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77285.desc k)) = true := by decide +kernel
theorem cuts_B27_77301 : (List.range' 77301 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77301.desc k)) = true := by decide +kernel
theorem cuts_B27_77317 : (List.range' 77317 16).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B27_77317.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 br3N 77109 8 ++ (entriesOf wordAt3 br3N 77117 8 ++ (entriesOf wordAt3 br3N 77125 8 ++ (entriesOf wordAt3 br3N 77133 8 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77141.desc 77141 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77157.desc 77157 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77173.desc 77173 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77189.desc 77189 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77205.desc 77205 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77221.desc 77221 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77237.desc 77237 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77253.desc 77253 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77269.desc 77269 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77285.desc 77285 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77301.desc 77301 16 ++ (entriesOf wordAt3 Z3Tree.Checks.B27_77317.desc 77317 16)))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 77109 77333 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 77381 77109 8 Z3Full.CoverChecks.Br28R_0.chunk_checked hfree) (csem_of_cuts cuts_Br28R_0))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 77381 77117 8 Z3Full.CoverChecks.Br28R_1.chunk_checked hfree) (csem_of_cuts cuts_Br28R_1))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 77381 77125 8 Z3Full.CoverChecks.Br28R_2.chunk_checked hfree) (csem_of_cuts cuts_Br28R_2))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 77381 77133 8 Z3Full.CoverChecks.Br28R_3.chunk_checked hfree) (csem_of_cuts cuts_Br28R_3))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77141.desc 77381 77141 16 Z3Tree.Checks.B27_77141.chunk_checked hfree) (csem_of_cuts cuts_B27_77141))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77157.desc 77381 77157 16 Z3Tree.Checks.B27_77157.chunk_checked hfree) (csem_of_cuts cuts_B27_77157))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77173.desc 77381 77173 16 Z3Tree.Checks.B27_77173.chunk_checked hfree) (csem_of_cuts cuts_B27_77173))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77189.desc 77381 77189 16 Z3Tree.Checks.B27_77189.chunk_checked hfree) (csem_of_cuts cuts_B27_77189))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77205.desc 77381 77205 16 Z3Tree.Checks.B27_77205.chunk_checked hfree) (csem_of_cuts cuts_B27_77205))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77221.desc 77381 77221 16 Z3Tree.Checks.B27_77221.chunk_checked hfree) (csem_of_cuts cuts_B27_77221))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77237.desc 77381 77237 16 Z3Tree.Checks.B27_77237.chunk_checked hfree) (csem_of_cuts cuts_B27_77237))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77253.desc 77381 77253 16 Z3Tree.Checks.B27_77253.chunk_checked hfree) (csem_of_cuts cuts_B27_77253))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77269.desc 77381 77269 16 Z3Tree.Checks.B27_77269.chunk_checked hfree) (csem_of_cuts cuts_B27_77269))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77285.desc 77381 77285 16 Z3Tree.Checks.B27_77285.chunk_checked hfree) (csem_of_cuts cuts_B27_77285))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B27_77301.desc 77381 77301 16 Z3Tree.Checks.B27_77301.chunk_checked hfree) (csem_of_cuts cuts_B27_77301))
    (bsem_mk (psem_of_all Z3Tree.Checks.B27_77317.desc 77381 77317 16 Z3Tree.Checks.B27_77317.chunk_checked hfree) (csem_of_cuts cuts_B27_77317))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB28_0
