import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B19_40547
import Zimin.F42.Z3Tree.Checks.B19_40675
import Zimin.F42.Z3Tree.Checks.B19_40803
import Zimin.F42.Z3Tree.Checks.B19_40931
import Zimin.F42.Z3Tree.Checks.B19_41059
import Zimin.F42.Z3Tree.Checks.B19_41187
import Zimin.F42.Z3Tree.Checks.B19_41315
import Zimin.F42.Z3Tree.Checks.B19_41443
import Zimin.F42.Z3Tree.Checks.B19_41571
import Zimin.F42.Z3Tree.Checks.B19_41699
import Zimin.F42.Z3Tree.Checks.B19_41827
import Zimin.F42.Z3Tree.Checks.B19_41955
import Zimin.F42.Z3Tree.Checks.B19_42083
import Zimin.F42.Z3Tree.Checks.B19_42211
import Zimin.F42.Z3Tree.Checks.B19_42339
import Zimin.F42.Z3Tree.Checks.B19_42467
import Zimin.F42.Z3Tree.Checks.B19_42595
import Zimin.F42.Z3Tree.Checks.B19_42723
import Zimin.F42.Z3Tree.Checks.B19_42851
import Zimin.F42.Z3Tree.Checks.B19_42979
import Zimin.F42.Z3Tree.Checks.B19_43107
import Zimin.F42.Z3Tree.Checks.B19_43235
import Zimin.F42.Z3Tree.Checks.B19_43363
import Zimin.F42.Z3Tree.Checks.B19_43491

/-!
# Boundary and dictionary — G.SegB20_1: the check (C) and the pairs of the group SegB20_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 40547 … 43618, 3271 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB20_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B19_40547 : (List.range' 40547 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40547.desc k)) = true := by decide +kernel
theorem cuts_B19_40675 : (List.range' 40675 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40675.desc k)) = true := by decide +kernel
theorem cuts_B19_40803 : (List.range' 40803 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40803.desc k)) = true := by decide +kernel
theorem cuts_B19_40931 : (List.range' 40931 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40931.desc k)) = true := by decide +kernel
theorem cuts_B19_41059 : (List.range' 41059 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41059.desc k)) = true := by decide +kernel
theorem cuts_B19_41187 : (List.range' 41187 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41187.desc k)) = true := by decide +kernel
theorem cuts_B19_41315 : (List.range' 41315 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41315.desc k)) = true := by decide +kernel
theorem cuts_B19_41443 : (List.range' 41443 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41443.desc k)) = true := by decide +kernel
theorem cuts_B19_41571 : (List.range' 41571 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41571.desc k)) = true := by decide +kernel
theorem cuts_B19_41699 : (List.range' 41699 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41699.desc k)) = true := by decide +kernel
theorem cuts_B19_41827 : (List.range' 41827 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41827.desc k)) = true := by decide +kernel
theorem cuts_B19_41955 : (List.range' 41955 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_41955.desc k)) = true := by decide +kernel
theorem cuts_B19_42083 : (List.range' 42083 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42083.desc k)) = true := by decide +kernel
theorem cuts_B19_42211 : (List.range' 42211 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42211.desc k)) = true := by decide +kernel
theorem cuts_B19_42339 : (List.range' 42339 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42339.desc k)) = true := by decide +kernel
theorem cuts_B19_42467 : (List.range' 42467 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42467.desc k)) = true := by decide +kernel
theorem cuts_B19_42595 : (List.range' 42595 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42595.desc k)) = true := by decide +kernel
theorem cuts_B19_42723 : (List.range' 42723 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42723.desc k)) = true := by decide +kernel
theorem cuts_B19_42851 : (List.range' 42851 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42851.desc k)) = true := by decide +kernel
theorem cuts_B19_42979 : (List.range' 42979 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_42979.desc k)) = true := by decide +kernel
theorem cuts_B19_43107 : (List.range' 43107 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_43107.desc k)) = true := by decide +kernel
theorem cuts_B19_43235 : (List.range' 43235 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_43235.desc k)) = true := by decide +kernel
theorem cuts_B19_43363 : (List.range' 43363 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_43363.desc k)) = true := by decide +kernel
theorem cuts_B19_43491 : (List.range' 43491 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_43491.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B19_40547.desc 40547 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_40675.desc 40675 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_40803.desc 40803 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_40931.desc 40931 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41059.desc 41059 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41187.desc 41187 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41315.desc 41315 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41443.desc 41443 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41571.desc 41571 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41699.desc 41699 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41827.desc 41827 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_41955.desc 41955 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42083.desc 42083 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42211.desc 42211 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42339.desc 42339 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42467.desc 42467 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42595.desc 42595 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42723.desc 42723 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42851.desc 42851 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_42979.desc 42979 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_43107.desc 43107 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_43235.desc 43235 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_43363.desc 43363 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_43491.desc 43491 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 40547 43619 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_40547.desc 54811 40547 128 Z3Tree.Checks.B19_40547.chunk_checked hfree) (csem_of_cuts cuts_B19_40547))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_40675.desc 54811 40675 128 Z3Tree.Checks.B19_40675.chunk_checked hfree) (csem_of_cuts cuts_B19_40675))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_40803.desc 54811 40803 128 Z3Tree.Checks.B19_40803.chunk_checked hfree) (csem_of_cuts cuts_B19_40803))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_40931.desc 54811 40931 128 Z3Tree.Checks.B19_40931.chunk_checked hfree) (csem_of_cuts cuts_B19_40931))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41059.desc 54811 41059 128 Z3Tree.Checks.B19_41059.chunk_checked hfree) (csem_of_cuts cuts_B19_41059))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41187.desc 54811 41187 128 Z3Tree.Checks.B19_41187.chunk_checked hfree) (csem_of_cuts cuts_B19_41187))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41315.desc 54811 41315 128 Z3Tree.Checks.B19_41315.chunk_checked hfree) (csem_of_cuts cuts_B19_41315))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41443.desc 54811 41443 128 Z3Tree.Checks.B19_41443.chunk_checked hfree) (csem_of_cuts cuts_B19_41443))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41571.desc 54811 41571 128 Z3Tree.Checks.B19_41571.chunk_checked hfree) (csem_of_cuts cuts_B19_41571))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41699.desc 54811 41699 128 Z3Tree.Checks.B19_41699.chunk_checked hfree) (csem_of_cuts cuts_B19_41699))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41827.desc 54811 41827 128 Z3Tree.Checks.B19_41827.chunk_checked hfree) (csem_of_cuts cuts_B19_41827))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_41955.desc 54811 41955 128 Z3Tree.Checks.B19_41955.chunk_checked hfree) (csem_of_cuts cuts_B19_41955))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42083.desc 54811 42083 128 Z3Tree.Checks.B19_42083.chunk_checked hfree) (csem_of_cuts cuts_B19_42083))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42211.desc 54811 42211 128 Z3Tree.Checks.B19_42211.chunk_checked hfree) (csem_of_cuts cuts_B19_42211))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42339.desc 54811 42339 128 Z3Tree.Checks.B19_42339.chunk_checked hfree) (csem_of_cuts cuts_B19_42339))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42467.desc 54811 42467 128 Z3Tree.Checks.B19_42467.chunk_checked hfree) (csem_of_cuts cuts_B19_42467))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42595.desc 54811 42595 128 Z3Tree.Checks.B19_42595.chunk_checked hfree) (csem_of_cuts cuts_B19_42595))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42723.desc 54811 42723 128 Z3Tree.Checks.B19_42723.chunk_checked hfree) (csem_of_cuts cuts_B19_42723))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42851.desc 54811 42851 128 Z3Tree.Checks.B19_42851.chunk_checked hfree) (csem_of_cuts cuts_B19_42851))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_42979.desc 54811 42979 128 Z3Tree.Checks.B19_42979.chunk_checked hfree) (csem_of_cuts cuts_B19_42979))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_43107.desc 54811 43107 128 Z3Tree.Checks.B19_43107.chunk_checked hfree) (csem_of_cuts cuts_B19_43107))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_43235.desc 54811 43235 128 Z3Tree.Checks.B19_43235.chunk_checked hfree) (csem_of_cuts cuts_B19_43235))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_43363.desc 54811 43363 128 Z3Tree.Checks.B19_43363.chunk_checked hfree) (csem_of_cuts cuts_B19_43363))
    (bsem_mk (psem_of_all Z3Tree.Checks.B19_43491.desc 54811 43491 128 Z3Tree.Checks.B19_43491.chunk_checked hfree) (csem_of_cuts cuts_B19_43491))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB20_1
