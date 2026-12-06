import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B20_47827
import Zimin.F42.Z3Tree.Checks.B20_47891
import Zimin.F42.Z3Tree.Checks.B20_47955
import Zimin.F42.Z3Tree.Checks.B20_48019
import Zimin.F42.Z3Tree.Checks.B20_48083
import Zimin.F42.Z3Tree.Checks.B20_48147
import Zimin.F42.Z3Tree.Checks.B20_48211
import Zimin.F42.Z3Tree.Checks.B20_48275
import Zimin.F42.Z3Tree.Checks.B20_48339
import Zimin.F42.Z3Tree.Checks.B20_48403
import Zimin.F42.Z3Tree.Checks.B20_48467
import Zimin.F42.Z3Tree.Checks.B20_48531
import Zimin.F42.Z3Tree.Checks.B20_48595
import Zimin.F42.Z3Tree.Checks.B20_48659
import Zimin.F42.Z3Tree.Checks.B20_48723
import Zimin.F42.Z3Tree.Checks.B20_48787
import Zimin.F42.Z3Tree.Checks.B20_48851
import Zimin.F42.Z3Tree.Checks.B20_48915
import Zimin.F42.Z3Tree.Checks.B20_48979
import Zimin.F42.Z3Tree.Checks.B20_49043
import Zimin.F42.Z3Tree.Checks.B20_49107
import Zimin.F42.Z3Tree.Checks.B20_49171
import Zimin.F42.Z3Tree.Checks.B20_49235
import Zimin.F42.Z3Tree.Checks.B20_49299

/-!
# Boundary and dictionary — G.SegB21_1: the check (C) and the pairs of the group SegB21_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 47827 … 49362, 1680 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB21_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B20_47827 : (List.range' 47827 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47827.desc k)) = true := by decide +kernel
theorem cuts_B20_47891 : (List.range' 47891 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47891.desc k)) = true := by decide +kernel
theorem cuts_B20_47955 : (List.range' 47955 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47955.desc k)) = true := by decide +kernel
theorem cuts_B20_48019 : (List.range' 48019 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48019.desc k)) = true := by decide +kernel
theorem cuts_B20_48083 : (List.range' 48083 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48083.desc k)) = true := by decide +kernel
theorem cuts_B20_48147 : (List.range' 48147 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48147.desc k)) = true := by decide +kernel
theorem cuts_B20_48211 : (List.range' 48211 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48211.desc k)) = true := by decide +kernel
theorem cuts_B20_48275 : (List.range' 48275 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48275.desc k)) = true := by decide +kernel
theorem cuts_B20_48339 : (List.range' 48339 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48339.desc k)) = true := by decide +kernel
theorem cuts_B20_48403 : (List.range' 48403 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48403.desc k)) = true := by decide +kernel
theorem cuts_B20_48467 : (List.range' 48467 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48467.desc k)) = true := by decide +kernel
theorem cuts_B20_48531 : (List.range' 48531 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48531.desc k)) = true := by decide +kernel
theorem cuts_B20_48595 : (List.range' 48595 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48595.desc k)) = true := by decide +kernel
theorem cuts_B20_48659 : (List.range' 48659 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48659.desc k)) = true := by decide +kernel
theorem cuts_B20_48723 : (List.range' 48723 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48723.desc k)) = true := by decide +kernel
theorem cuts_B20_48787 : (List.range' 48787 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48787.desc k)) = true := by decide +kernel
theorem cuts_B20_48851 : (List.range' 48851 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48851.desc k)) = true := by decide +kernel
theorem cuts_B20_48915 : (List.range' 48915 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48915.desc k)) = true := by decide +kernel
theorem cuts_B20_48979 : (List.range' 48979 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_48979.desc k)) = true := by decide +kernel
theorem cuts_B20_49043 : (List.range' 49043 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49043.desc k)) = true := by decide +kernel
theorem cuts_B20_49107 : (List.range' 49107 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49107.desc k)) = true := by decide +kernel
theorem cuts_B20_49171 : (List.range' 49171 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49171.desc k)) = true := by decide +kernel
theorem cuts_B20_49235 : (List.range' 49235 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49235.desc k)) = true := by decide +kernel
theorem cuts_B20_49299 : (List.range' 49299 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_49299.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B20_47827.desc 47827 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47891.desc 47891 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47955.desc 47955 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48019.desc 48019 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48083.desc 48083 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48147.desc 48147 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48211.desc 48211 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48275.desc 48275 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48339.desc 48339 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48403.desc 48403 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48467.desc 48467 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48531.desc 48531 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48595.desc 48595 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48659.desc 48659 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48723.desc 48723 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48787.desc 48787 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48851.desc 48851 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48915.desc 48915 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_48979.desc 48979 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49043.desc 49043 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49107.desc 49107 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49171.desc 49171 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49235.desc 49235 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_49299.desc 49299 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 47827 49363 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47827.desc 62275 47827 64 Z3Tree.Checks.B20_47827.chunk_checked hfree) (csem_of_cuts cuts_B20_47827))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47891.desc 62275 47891 64 Z3Tree.Checks.B20_47891.chunk_checked hfree) (csem_of_cuts cuts_B20_47891))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47955.desc 62275 47955 64 Z3Tree.Checks.B20_47955.chunk_checked hfree) (csem_of_cuts cuts_B20_47955))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48019.desc 62275 48019 64 Z3Tree.Checks.B20_48019.chunk_checked hfree) (csem_of_cuts cuts_B20_48019))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48083.desc 62275 48083 64 Z3Tree.Checks.B20_48083.chunk_checked hfree) (csem_of_cuts cuts_B20_48083))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48147.desc 62275 48147 64 Z3Tree.Checks.B20_48147.chunk_checked hfree) (csem_of_cuts cuts_B20_48147))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48211.desc 62275 48211 64 Z3Tree.Checks.B20_48211.chunk_checked hfree) (csem_of_cuts cuts_B20_48211))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48275.desc 62275 48275 64 Z3Tree.Checks.B20_48275.chunk_checked hfree) (csem_of_cuts cuts_B20_48275))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48339.desc 62275 48339 64 Z3Tree.Checks.B20_48339.chunk_checked hfree) (csem_of_cuts cuts_B20_48339))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48403.desc 62275 48403 64 Z3Tree.Checks.B20_48403.chunk_checked hfree) (csem_of_cuts cuts_B20_48403))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48467.desc 62275 48467 64 Z3Tree.Checks.B20_48467.chunk_checked hfree) (csem_of_cuts cuts_B20_48467))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48531.desc 62275 48531 64 Z3Tree.Checks.B20_48531.chunk_checked hfree) (csem_of_cuts cuts_B20_48531))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48595.desc 62275 48595 64 Z3Tree.Checks.B20_48595.chunk_checked hfree) (csem_of_cuts cuts_B20_48595))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48659.desc 62275 48659 64 Z3Tree.Checks.B20_48659.chunk_checked hfree) (csem_of_cuts cuts_B20_48659))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48723.desc 62275 48723 64 Z3Tree.Checks.B20_48723.chunk_checked hfree) (csem_of_cuts cuts_B20_48723))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48787.desc 62275 48787 64 Z3Tree.Checks.B20_48787.chunk_checked hfree) (csem_of_cuts cuts_B20_48787))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48851.desc 62275 48851 64 Z3Tree.Checks.B20_48851.chunk_checked hfree) (csem_of_cuts cuts_B20_48851))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48915.desc 62275 48915 64 Z3Tree.Checks.B20_48915.chunk_checked hfree) (csem_of_cuts cuts_B20_48915))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_48979.desc 62275 48979 64 Z3Tree.Checks.B20_48979.chunk_checked hfree) (csem_of_cuts cuts_B20_48979))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49043.desc 62275 49043 64 Z3Tree.Checks.B20_49043.chunk_checked hfree) (csem_of_cuts cuts_B20_49043))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49107.desc 62275 49107 64 Z3Tree.Checks.B20_49107.chunk_checked hfree) (csem_of_cuts cuts_B20_49107))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49171.desc 62275 49171 64 Z3Tree.Checks.B20_49171.chunk_checked hfree) (csem_of_cuts cuts_B20_49171))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_49235.desc 62275 49235 64 Z3Tree.Checks.B20_49235.chunk_checked hfree) (csem_of_cuts cuts_B20_49235))
    (bsem_mk (psem_of_all Z3Tree.Checks.B20_49299.desc 62275 49299 64 Z3Tree.Checks.B20_49299.chunk_checked hfree) (csem_of_cuts cuts_B20_49299))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB21_1
