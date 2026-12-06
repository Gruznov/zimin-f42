import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B21_60955
import Zimin.F42.Z3Tree.Checks.B21_61019
import Zimin.F42.Z3Tree.Checks.B21_61083
import Zimin.F42.Z3Tree.Checks.B21_61147
import Zimin.F42.Z3Tree.Checks.B21_61211
import Zimin.F42.Z3Tree.Checks.B21_61275
import Zimin.F42.Z3Tree.Checks.B21_61339
import Zimin.F42.Z3Tree.Checks.B21_61403
import Zimin.F42.Z3Tree.Checks.B21_61467
import Zimin.F42.Z3Tree.Checks.B21_61531
import Zimin.F42.Z3Tree.Checks.B21_61595
import Zimin.F42.Z3Tree.Checks.B21_61659
import Zimin.F42.Z3Tree.Checks.B21_61723
import Zimin.F42.Z3Tree.Checks.B21_61787
import Zimin.F42.Z3Tree.Checks.B21_61851
import Zimin.F42.Z3Tree.Checks.B21_61915
import Zimin.F42.Z3Tree.Checks.B21_61979
import Zimin.F42.Z3Tree.Checks.B21_62043
import Zimin.F42.Z3Tree.Checks.B21_62107
import Zimin.F42.Z3Tree.Checks.B21_62171
import Zimin.F42.Z3Tree.Checks.B21_62235

/-!
# Boundary and dictionary — G.SegB22_4: the check (C) and the pairs of the group SegB22_4

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 21
pieces, IDs 60955 … 62274, 1601 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB22_4
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B21_60955 : (List.range' 60955 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_60955.desc k)) = true := by decide +kernel
theorem cuts_B21_61019 : (List.range' 61019 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61019.desc k)) = true := by decide +kernel
theorem cuts_B21_61083 : (List.range' 61083 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61083.desc k)) = true := by decide +kernel
theorem cuts_B21_61147 : (List.range' 61147 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61147.desc k)) = true := by decide +kernel
theorem cuts_B21_61211 : (List.range' 61211 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61211.desc k)) = true := by decide +kernel
theorem cuts_B21_61275 : (List.range' 61275 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61275.desc k)) = true := by decide +kernel
theorem cuts_B21_61339 : (List.range' 61339 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61339.desc k)) = true := by decide +kernel
theorem cuts_B21_61403 : (List.range' 61403 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61403.desc k)) = true := by decide +kernel
theorem cuts_B21_61467 : (List.range' 61467 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61467.desc k)) = true := by decide +kernel
theorem cuts_B21_61531 : (List.range' 61531 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61531.desc k)) = true := by decide +kernel
theorem cuts_B21_61595 : (List.range' 61595 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61595.desc k)) = true := by decide +kernel
theorem cuts_B21_61659 : (List.range' 61659 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61659.desc k)) = true := by decide +kernel
theorem cuts_B21_61723 : (List.range' 61723 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61723.desc k)) = true := by decide +kernel
theorem cuts_B21_61787 : (List.range' 61787 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61787.desc k)) = true := by decide +kernel
theorem cuts_B21_61851 : (List.range' 61851 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61851.desc k)) = true := by decide +kernel
theorem cuts_B21_61915 : (List.range' 61915 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61915.desc k)) = true := by decide +kernel
theorem cuts_B21_61979 : (List.range' 61979 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_61979.desc k)) = true := by decide +kernel
theorem cuts_B21_62043 : (List.range' 62043 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_62043.desc k)) = true := by decide +kernel
theorem cuts_B21_62107 : (List.range' 62107 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_62107.desc k)) = true := by decide +kernel
theorem cuts_B21_62171 : (List.range' 62171 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_62171.desc k)) = true := by decide +kernel
theorem cuts_B21_62235 : (List.range' 62235 40).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_62235.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B21_60955.desc 60955 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61019.desc 61019 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61083.desc 61083 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61147.desc 61147 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61211.desc 61211 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61275.desc 61275 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61339.desc 61339 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61403.desc 61403 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61467.desc 61467 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61531.desc 61531 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61595.desc 61595 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61659.desc 61659 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61723.desc 61723 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61787.desc 61787 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61851.desc 61851 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61915.desc 61915 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_61979.desc 61979 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_62043.desc 62043 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_62107.desc 62107 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_62171.desc 62171 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_62235.desc 62235 40))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 60955 62275 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_60955.desc 68187 60955 64 Z3Tree.Checks.B21_60955.chunk_checked hfree) (csem_of_cuts cuts_B21_60955))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61019.desc 68187 61019 64 Z3Tree.Checks.B21_61019.chunk_checked hfree) (csem_of_cuts cuts_B21_61019))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61083.desc 68187 61083 64 Z3Tree.Checks.B21_61083.chunk_checked hfree) (csem_of_cuts cuts_B21_61083))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61147.desc 68187 61147 64 Z3Tree.Checks.B21_61147.chunk_checked hfree) (csem_of_cuts cuts_B21_61147))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61211.desc 68187 61211 64 Z3Tree.Checks.B21_61211.chunk_checked hfree) (csem_of_cuts cuts_B21_61211))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61275.desc 68187 61275 64 Z3Tree.Checks.B21_61275.chunk_checked hfree) (csem_of_cuts cuts_B21_61275))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61339.desc 68187 61339 64 Z3Tree.Checks.B21_61339.chunk_checked hfree) (csem_of_cuts cuts_B21_61339))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61403.desc 68187 61403 64 Z3Tree.Checks.B21_61403.chunk_checked hfree) (csem_of_cuts cuts_B21_61403))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61467.desc 68187 61467 64 Z3Tree.Checks.B21_61467.chunk_checked hfree) (csem_of_cuts cuts_B21_61467))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61531.desc 68187 61531 64 Z3Tree.Checks.B21_61531.chunk_checked hfree) (csem_of_cuts cuts_B21_61531))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61595.desc 68187 61595 64 Z3Tree.Checks.B21_61595.chunk_checked hfree) (csem_of_cuts cuts_B21_61595))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61659.desc 68187 61659 64 Z3Tree.Checks.B21_61659.chunk_checked hfree) (csem_of_cuts cuts_B21_61659))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61723.desc 68187 61723 64 Z3Tree.Checks.B21_61723.chunk_checked hfree) (csem_of_cuts cuts_B21_61723))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61787.desc 68187 61787 64 Z3Tree.Checks.B21_61787.chunk_checked hfree) (csem_of_cuts cuts_B21_61787))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61851.desc 68187 61851 64 Z3Tree.Checks.B21_61851.chunk_checked hfree) (csem_of_cuts cuts_B21_61851))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61915.desc 68187 61915 64 Z3Tree.Checks.B21_61915.chunk_checked hfree) (csem_of_cuts cuts_B21_61915))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_61979.desc 68187 61979 64 Z3Tree.Checks.B21_61979.chunk_checked hfree) (csem_of_cuts cuts_B21_61979))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_62043.desc 68187 62043 64 Z3Tree.Checks.B21_62043.chunk_checked hfree) (csem_of_cuts cuts_B21_62043))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_62107.desc 68187 62107 64 Z3Tree.Checks.B21_62107.chunk_checked hfree) (csem_of_cuts cuts_B21_62107))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_62171.desc 68187 62171 64 Z3Tree.Checks.B21_62171.chunk_checked hfree) (csem_of_cuts cuts_B21_62171))
    (bsem_mk (psem_of_all Z3Tree.Checks.B21_62235.desc 68187 62235 40 Z3Tree.Checks.B21_62235.chunk_checked hfree) (csem_of_cuts cuts_B21_62235)))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB22_4
