import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B16_18187
import Zimin.F42.Z3Tree.Checks.B16_18315
import Zimin.F42.Z3Tree.Checks.B16_18443
import Zimin.F42.Z3Tree.Checks.B16_18571
import Zimin.F42.Z3Tree.Checks.B16_18699
import Zimin.F42.Z3Tree.Checks.B16_18827
import Zimin.F42.Z3Tree.Checks.B16_18955
import Zimin.F42.Z3Tree.Checks.B16_19083
import Zimin.F42.Z3Tree.Checks.B16_19211
import Zimin.F42.Z3Tree.Checks.B16_19339
import Zimin.F42.Z3Tree.Checks.B16_19467
import Zimin.F42.Z3Tree.Checks.B16_19595
import Zimin.F42.Z3Tree.Checks.B16_19723
import Zimin.F42.Z3Tree.Checks.B16_19851
import Zimin.F42.Z3Tree.Checks.B16_19979
import Zimin.F42.Z3Tree.Checks.B16_20107
import Zimin.F42.Z3Tree.Checks.B16_20235
import Zimin.F42.Z3Tree.Checks.B16_20363
import Zimin.F42.Z3Tree.Checks.B16_20491
import Zimin.F42.Z3Tree.Checks.B16_20619
import Zimin.F42.Z3Tree.Checks.B16_20747
import Zimin.F42.Z3Tree.Checks.B16_20875
import Zimin.F42.Z3Tree.Checks.B16_21003
import Zimin.F42.Z3Tree.Checks.B16_21131

/-!
# Boundary and dictionary — G.SegB17_1: the check (C) and the pairs of the group SegB17_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 18187 … 21258, 2426 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB17_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B16_18187 : (List.range' 18187 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18187.desc k)) = true := by decide +kernel
theorem cuts_B16_18315 : (List.range' 18315 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18315.desc k)) = true := by decide +kernel
theorem cuts_B16_18443 : (List.range' 18443 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18443.desc k)) = true := by decide +kernel
theorem cuts_B16_18571 : (List.range' 18571 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18571.desc k)) = true := by decide +kernel
theorem cuts_B16_18699 : (List.range' 18699 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18699.desc k)) = true := by decide +kernel
theorem cuts_B16_18827 : (List.range' 18827 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18827.desc k)) = true := by decide +kernel
theorem cuts_B16_18955 : (List.range' 18955 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18955.desc k)) = true := by decide +kernel
theorem cuts_B16_19083 : (List.range' 19083 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19083.desc k)) = true := by decide +kernel
theorem cuts_B16_19211 : (List.range' 19211 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19211.desc k)) = true := by decide +kernel
theorem cuts_B16_19339 : (List.range' 19339 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19339.desc k)) = true := by decide +kernel
theorem cuts_B16_19467 : (List.range' 19467 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19467.desc k)) = true := by decide +kernel
theorem cuts_B16_19595 : (List.range' 19595 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19595.desc k)) = true := by decide +kernel
theorem cuts_B16_19723 : (List.range' 19723 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19723.desc k)) = true := by decide +kernel
theorem cuts_B16_19851 : (List.range' 19851 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19851.desc k)) = true := by decide +kernel
theorem cuts_B16_19979 : (List.range' 19979 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_19979.desc k)) = true := by decide +kernel
theorem cuts_B16_20107 : (List.range' 20107 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_20107.desc k)) = true := by decide +kernel
theorem cuts_B16_20235 : (List.range' 20235 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_20235.desc k)) = true := by decide +kernel
theorem cuts_B16_20363 : (List.range' 20363 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_20363.desc k)) = true := by decide +kernel
theorem cuts_B16_20491 : (List.range' 20491 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_20491.desc k)) = true := by decide +kernel
theorem cuts_B16_20619 : (List.range' 20619 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_20619.desc k)) = true := by decide +kernel
theorem cuts_B16_20747 : (List.range' 20747 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_20747.desc k)) = true := by decide +kernel
theorem cuts_B16_20875 : (List.range' 20875 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_20875.desc k)) = true := by decide +kernel
theorem cuts_B16_21003 : (List.range' 21003 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_21003.desc k)) = true := by decide +kernel
theorem cuts_B16_21131 : (List.range' 21131 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_21131.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B16_18187.desc 18187 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_18315.desc 18315 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_18443.desc 18443 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_18571.desc 18571 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_18699.desc 18699 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_18827.desc 18827 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_18955.desc 18955 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19083.desc 19083 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19211.desc 19211 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19339.desc 19339 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19467.desc 19467 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19595.desc 19595 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19723.desc 19723 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19851.desc 19851 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_19979.desc 19979 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_20107.desc 20107 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_20235.desc 20235 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_20363.desc 20363 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_20491.desc 20491 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_20619.desc 20619 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_20747.desc 20747 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_20875.desc 20875 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_21003.desc 21003 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_21131.desc 21131 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 18187 21259 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_18187.desc 28897 18187 128 Z3Tree.Checks.B16_18187.chunk_checked hfree) (csem_of_cuts cuts_B16_18187))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_18315.desc 28897 18315 128 Z3Tree.Checks.B16_18315.chunk_checked hfree) (csem_of_cuts cuts_B16_18315))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_18443.desc 28897 18443 128 Z3Tree.Checks.B16_18443.chunk_checked hfree) (csem_of_cuts cuts_B16_18443))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_18571.desc 28897 18571 128 Z3Tree.Checks.B16_18571.chunk_checked hfree) (csem_of_cuts cuts_B16_18571))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_18699.desc 28897 18699 128 Z3Tree.Checks.B16_18699.chunk_checked hfree) (csem_of_cuts cuts_B16_18699))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_18827.desc 28897 18827 128 Z3Tree.Checks.B16_18827.chunk_checked hfree) (csem_of_cuts cuts_B16_18827))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_18955.desc 28897 18955 128 Z3Tree.Checks.B16_18955.chunk_checked hfree) (csem_of_cuts cuts_B16_18955))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19083.desc 28897 19083 128 Z3Tree.Checks.B16_19083.chunk_checked hfree) (csem_of_cuts cuts_B16_19083))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19211.desc 28897 19211 128 Z3Tree.Checks.B16_19211.chunk_checked hfree) (csem_of_cuts cuts_B16_19211))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19339.desc 28897 19339 128 Z3Tree.Checks.B16_19339.chunk_checked hfree) (csem_of_cuts cuts_B16_19339))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19467.desc 28897 19467 128 Z3Tree.Checks.B16_19467.chunk_checked hfree) (csem_of_cuts cuts_B16_19467))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19595.desc 28897 19595 128 Z3Tree.Checks.B16_19595.chunk_checked hfree) (csem_of_cuts cuts_B16_19595))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19723.desc 28897 19723 128 Z3Tree.Checks.B16_19723.chunk_checked hfree) (csem_of_cuts cuts_B16_19723))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19851.desc 28897 19851 128 Z3Tree.Checks.B16_19851.chunk_checked hfree) (csem_of_cuts cuts_B16_19851))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_19979.desc 28897 19979 128 Z3Tree.Checks.B16_19979.chunk_checked hfree) (csem_of_cuts cuts_B16_19979))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_20107.desc 28897 20107 128 Z3Tree.Checks.B16_20107.chunk_checked hfree) (csem_of_cuts cuts_B16_20107))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_20235.desc 28897 20235 128 Z3Tree.Checks.B16_20235.chunk_checked hfree) (csem_of_cuts cuts_B16_20235))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_20363.desc 28897 20363 128 Z3Tree.Checks.B16_20363.chunk_checked hfree) (csem_of_cuts cuts_B16_20363))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_20491.desc 28897 20491 128 Z3Tree.Checks.B16_20491.chunk_checked hfree) (csem_of_cuts cuts_B16_20491))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_20619.desc 28897 20619 128 Z3Tree.Checks.B16_20619.chunk_checked hfree) (csem_of_cuts cuts_B16_20619))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_20747.desc 28897 20747 128 Z3Tree.Checks.B16_20747.chunk_checked hfree) (csem_of_cuts cuts_B16_20747))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_20875.desc 28897 20875 128 Z3Tree.Checks.B16_20875.chunk_checked hfree) (csem_of_cuts cuts_B16_20875))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_21003.desc 28897 21003 128 Z3Tree.Checks.B16_21003.chunk_checked hfree) (csem_of_cuts cuts_B16_21003))
    (bsem_mk (psem_of_all Z3Tree.Checks.B16_21131.desc 28897 21131 128 Z3Tree.Checks.B16_21131.chunk_checked hfree) (csem_of_cuts cuts_B16_21131))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB17_1
