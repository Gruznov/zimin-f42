import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B22_62275
import Zimin.F42.Z3Tree.Checks.B22_62339
import Zimin.F42.Z3Tree.Checks.B22_62403
import Zimin.F42.Z3Tree.Checks.B22_62467
import Zimin.F42.Z3Tree.Checks.B22_62531
import Zimin.F42.Z3Tree.Checks.B22_62595
import Zimin.F42.Z3Tree.Checks.B22_62659
import Zimin.F42.Z3Tree.Checks.B22_62723
import Zimin.F42.Z3Tree.Checks.B22_62787
import Zimin.F42.Z3Tree.Checks.B22_62851
import Zimin.F42.Z3Tree.Checks.B22_62915
import Zimin.F42.Z3Tree.Checks.B22_62979
import Zimin.F42.Z3Tree.Checks.B22_63043
import Zimin.F42.Z3Tree.Checks.B22_63107
import Zimin.F42.Z3Tree.Checks.B22_63171
import Zimin.F42.Z3Tree.Checks.B22_63235
import Zimin.F42.Z3Tree.Checks.B22_63299
import Zimin.F42.Z3Tree.Checks.B22_63363
import Zimin.F42.Z3Tree.Checks.B22_63427
import Zimin.F42.Z3Tree.Checks.B22_63491
import Zimin.F42.Z3Tree.Checks.B22_63555
import Zimin.F42.Z3Tree.Checks.B22_63619
import Zimin.F42.Z3Tree.Checks.B22_63683
import Zimin.F42.Z3Tree.Checks.B22_63747

/-!
# Boundary and dictionary — G.SegB23_0: the check (C) and the pairs of the group SegB23_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 62275 … 63810, 1981 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB23_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B22_62275 : (List.range' 62275 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62275.desc k)) = true := by decide +kernel
theorem cuts_B22_62339 : (List.range' 62339 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62339.desc k)) = true := by decide +kernel
theorem cuts_B22_62403 : (List.range' 62403 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62403.desc k)) = true := by decide +kernel
theorem cuts_B22_62467 : (List.range' 62467 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62467.desc k)) = true := by decide +kernel
theorem cuts_B22_62531 : (List.range' 62531 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62531.desc k)) = true := by decide +kernel
theorem cuts_B22_62595 : (List.range' 62595 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62595.desc k)) = true := by decide +kernel
theorem cuts_B22_62659 : (List.range' 62659 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62659.desc k)) = true := by decide +kernel
theorem cuts_B22_62723 : (List.range' 62723 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62723.desc k)) = true := by decide +kernel
theorem cuts_B22_62787 : (List.range' 62787 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62787.desc k)) = true := by decide +kernel
theorem cuts_B22_62851 : (List.range' 62851 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62851.desc k)) = true := by decide +kernel
theorem cuts_B22_62915 : (List.range' 62915 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62915.desc k)) = true := by decide +kernel
theorem cuts_B22_62979 : (List.range' 62979 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_62979.desc k)) = true := by decide +kernel
theorem cuts_B22_63043 : (List.range' 63043 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63043.desc k)) = true := by decide +kernel
theorem cuts_B22_63107 : (List.range' 63107 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63107.desc k)) = true := by decide +kernel
theorem cuts_B22_63171 : (List.range' 63171 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63171.desc k)) = true := by decide +kernel
theorem cuts_B22_63235 : (List.range' 63235 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63235.desc k)) = true := by decide +kernel
theorem cuts_B22_63299 : (List.range' 63299 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63299.desc k)) = true := by decide +kernel
theorem cuts_B22_63363 : (List.range' 63363 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63363.desc k)) = true := by decide +kernel
theorem cuts_B22_63427 : (List.range' 63427 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63427.desc k)) = true := by decide +kernel
theorem cuts_B22_63491 : (List.range' 63491 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63491.desc k)) = true := by decide +kernel
theorem cuts_B22_63555 : (List.range' 63555 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63555.desc k)) = true := by decide +kernel
theorem cuts_B22_63619 : (List.range' 63619 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63619.desc k)) = true := by decide +kernel
theorem cuts_B22_63683 : (List.range' 63683 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63683.desc k)) = true := by decide +kernel
theorem cuts_B22_63747 : (List.range' 63747 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_63747.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B22_62275.desc 62275 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62339.desc 62339 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62403.desc 62403 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62467.desc 62467 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62531.desc 62531 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62595.desc 62595 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62659.desc 62659 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62723.desc 62723 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62787.desc 62787 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62851.desc 62851 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62915.desc 62915 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_62979.desc 62979 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63043.desc 63043 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63107.desc 63107 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63171.desc 63171 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63235.desc 63235 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63299.desc 63299 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63363.desc 63363 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63427.desc 63427 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63491.desc 63491 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63555.desc 63555 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63619.desc 63619 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63683.desc 63683 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_63747.desc 63747 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 62275 63811 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62275.desc 72391 62275 64 Z3Tree.Checks.B22_62275.chunk_checked hfree) (csem_of_cuts cuts_B22_62275))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62339.desc 72391 62339 64 Z3Tree.Checks.B22_62339.chunk_checked hfree) (csem_of_cuts cuts_B22_62339))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62403.desc 72391 62403 64 Z3Tree.Checks.B22_62403.chunk_checked hfree) (csem_of_cuts cuts_B22_62403))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62467.desc 72391 62467 64 Z3Tree.Checks.B22_62467.chunk_checked hfree) (csem_of_cuts cuts_B22_62467))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62531.desc 72391 62531 64 Z3Tree.Checks.B22_62531.chunk_checked hfree) (csem_of_cuts cuts_B22_62531))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62595.desc 72391 62595 64 Z3Tree.Checks.B22_62595.chunk_checked hfree) (csem_of_cuts cuts_B22_62595))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62659.desc 72391 62659 64 Z3Tree.Checks.B22_62659.chunk_checked hfree) (csem_of_cuts cuts_B22_62659))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62723.desc 72391 62723 64 Z3Tree.Checks.B22_62723.chunk_checked hfree) (csem_of_cuts cuts_B22_62723))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62787.desc 72391 62787 64 Z3Tree.Checks.B22_62787.chunk_checked hfree) (csem_of_cuts cuts_B22_62787))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62851.desc 72391 62851 64 Z3Tree.Checks.B22_62851.chunk_checked hfree) (csem_of_cuts cuts_B22_62851))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62915.desc 72391 62915 64 Z3Tree.Checks.B22_62915.chunk_checked hfree) (csem_of_cuts cuts_B22_62915))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_62979.desc 72391 62979 64 Z3Tree.Checks.B22_62979.chunk_checked hfree) (csem_of_cuts cuts_B22_62979))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63043.desc 72391 63043 64 Z3Tree.Checks.B22_63043.chunk_checked hfree) (csem_of_cuts cuts_B22_63043))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63107.desc 72391 63107 64 Z3Tree.Checks.B22_63107.chunk_checked hfree) (csem_of_cuts cuts_B22_63107))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63171.desc 72391 63171 64 Z3Tree.Checks.B22_63171.chunk_checked hfree) (csem_of_cuts cuts_B22_63171))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63235.desc 72391 63235 64 Z3Tree.Checks.B22_63235.chunk_checked hfree) (csem_of_cuts cuts_B22_63235))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63299.desc 72391 63299 64 Z3Tree.Checks.B22_63299.chunk_checked hfree) (csem_of_cuts cuts_B22_63299))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63363.desc 72391 63363 64 Z3Tree.Checks.B22_63363.chunk_checked hfree) (csem_of_cuts cuts_B22_63363))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63427.desc 72391 63427 64 Z3Tree.Checks.B22_63427.chunk_checked hfree) (csem_of_cuts cuts_B22_63427))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63491.desc 72391 63491 64 Z3Tree.Checks.B22_63491.chunk_checked hfree) (csem_of_cuts cuts_B22_63491))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63555.desc 72391 63555 64 Z3Tree.Checks.B22_63555.chunk_checked hfree) (csem_of_cuts cuts_B22_63555))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63619.desc 72391 63619 64 Z3Tree.Checks.B22_63619.chunk_checked hfree) (csem_of_cuts cuts_B22_63619))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_63683.desc 72391 63683 64 Z3Tree.Checks.B22_63683.chunk_checked hfree) (csem_of_cuts cuts_B22_63683))
    (bsem_mk (psem_of_all Z3Tree.Checks.B22_63747.desc 72391 63747 64 Z3Tree.Checks.B22_63747.chunk_checked hfree) (csem_of_cuts cuts_B22_63747))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB23_0
