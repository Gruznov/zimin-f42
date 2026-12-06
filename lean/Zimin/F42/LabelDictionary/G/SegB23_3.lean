import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B22_66883
import Zimin.F42.Z3Tree.Checks.B22_66947
import Zimin.F42.Z3Tree.Checks.B22_67011
import Zimin.F42.Z3Tree.Checks.B22_67075
import Zimin.F42.Z3Tree.Checks.B22_67139
import Zimin.F42.Z3Tree.Checks.B22_67203
import Zimin.F42.Z3Tree.Checks.B22_67267
import Zimin.F42.Z3Tree.Checks.B22_67331
import Zimin.F42.Z3Tree.Checks.B22_67395
import Zimin.F42.Z3Tree.Checks.B22_67459
import Zimin.F42.Z3Tree.Checks.B22_67523
import Zimin.F42.Z3Tree.Checks.B22_67587
import Zimin.F42.Z3Tree.Checks.B22_67651
import Zimin.F42.Z3Tree.Checks.B22_67715
import Zimin.F42.Z3Tree.Checks.B22_67779
import Zimin.F42.Z3Tree.Checks.B22_67843
import Zimin.F42.Z3Tree.Checks.B22_67907
import Zimin.F42.Z3Tree.Checks.B22_67971
import Zimin.F42.Z3Tree.Checks.B22_68035
import Zimin.F42.Z3Tree.Checks.B22_68099
import Zimin.F42.Z3Tree.Checks.B22_68163

/-!
# Boundary and dictionary — G.SegB23_3: the check (C) and the pairs of the group SegB23_3

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 21
pieces, IDs 66883 … 68186, 1686 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB23_3
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B22_66883 : (List.range' 66883 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66883.desc k)) = true := by decide +kernel
theorem cuts_B22_66947 : (List.range' 66947 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_66947.desc k)) = true := by decide +kernel
theorem cuts_B22_67011 : (List.range' 67011 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67011.desc k)) = true := by decide +kernel
theorem cuts_B22_67075 : (List.range' 67075 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67075.desc k)) = true := by decide +kernel
theorem cuts_B22_67139 : (List.range' 67139 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67139.desc k)) = true := by decide +kernel
theorem cuts_B22_67203 : (List.range' 67203 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67203.desc k)) = true := by decide +kernel
theorem cuts_B22_67267 : (List.range' 67267 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67267.desc k)) = true := by decide +kernel
theorem cuts_B22_67331 : (List.range' 67331 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67331.desc k)) = true := by decide +kernel
theorem cuts_B22_67395 : (List.range' 67395 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67395.desc k)) = true := by decide +kernel
theorem cuts_B22_67459 : (List.range' 67459 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67459.desc k)) = true := by decide +kernel
theorem cuts_B22_67523 : (List.range' 67523 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67523.desc k)) = true := by decide +kernel
theorem cuts_B22_67587 : (List.range' 67587 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67587.desc k)) = true := by decide +kernel
theorem cuts_B22_67651 : (List.range' 67651 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67651.desc k)) = true := by decide +kernel
theorem cuts_B22_67715 : (List.range' 67715 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67715.desc k)) = true := by decide +kernel
theorem cuts_B22_67779 : (List.range' 67779 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67779.desc k)) = true := by decide +kernel
theorem cuts_B22_67843 : (List.range' 67843 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67843.desc k)) = true := by decide +kernel
theorem cuts_B22_67907 : (List.range' 67907 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67907.desc k)) = true := by decide +kernel
theorem cuts_B22_67971 : (List.range' 67971 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_67971.desc k)) = true := by decide +kernel
theorem cuts_B22_68035 : (List.range' 68035 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_68035.desc k)) = true := by decide +kernel
theorem cuts_B22_68099 : (List.range' 68099 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_68099.desc k)) = true := by decide +kernel
theorem cuts_B22_68163 : (List.range' 68163 24).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B22_68163.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B22_66883.desc 66883 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_66947.desc 66947 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67011.desc 67011 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67075.desc 67075 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67139.desc 67139 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67203.desc 67203 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67267.desc 67267 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67331.desc 67331 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67395.desc 67395 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67459.desc 67459 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67523.desc 67523 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67587.desc 67587 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67651.desc 67651 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67715.desc 67715 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67779.desc 67779 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67843.desc 67843 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67907.desc 67907 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_67971.desc 67971 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_68035.desc 68035 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_68099.desc 68099 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B22_68163.desc 68163 24))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 66883 68187 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66883.desc 72391 66883 64 Z3Tree.Checks.B22_66883.chunk_checked hfree) (csem_of_cuts cuts_B22_66883))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_66947.desc 72391 66947 64 Z3Tree.Checks.B22_66947.chunk_checked hfree) (csem_of_cuts cuts_B22_66947))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67011.desc 72391 67011 64 Z3Tree.Checks.B22_67011.chunk_checked hfree) (csem_of_cuts cuts_B22_67011))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67075.desc 72391 67075 64 Z3Tree.Checks.B22_67075.chunk_checked hfree) (csem_of_cuts cuts_B22_67075))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67139.desc 72391 67139 64 Z3Tree.Checks.B22_67139.chunk_checked hfree) (csem_of_cuts cuts_B22_67139))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67203.desc 72391 67203 64 Z3Tree.Checks.B22_67203.chunk_checked hfree) (csem_of_cuts cuts_B22_67203))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67267.desc 72391 67267 64 Z3Tree.Checks.B22_67267.chunk_checked hfree) (csem_of_cuts cuts_B22_67267))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67331.desc 72391 67331 64 Z3Tree.Checks.B22_67331.chunk_checked hfree) (csem_of_cuts cuts_B22_67331))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67395.desc 72391 67395 64 Z3Tree.Checks.B22_67395.chunk_checked hfree) (csem_of_cuts cuts_B22_67395))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67459.desc 72391 67459 64 Z3Tree.Checks.B22_67459.chunk_checked hfree) (csem_of_cuts cuts_B22_67459))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67523.desc 72391 67523 64 Z3Tree.Checks.B22_67523.chunk_checked hfree) (csem_of_cuts cuts_B22_67523))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67587.desc 72391 67587 64 Z3Tree.Checks.B22_67587.chunk_checked hfree) (csem_of_cuts cuts_B22_67587))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67651.desc 72391 67651 64 Z3Tree.Checks.B22_67651.chunk_checked hfree) (csem_of_cuts cuts_B22_67651))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67715.desc 72391 67715 64 Z3Tree.Checks.B22_67715.chunk_checked hfree) (csem_of_cuts cuts_B22_67715))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67779.desc 72391 67779 64 Z3Tree.Checks.B22_67779.chunk_checked hfree) (csem_of_cuts cuts_B22_67779))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67843.desc 72391 67843 64 Z3Tree.Checks.B22_67843.chunk_checked hfree) (csem_of_cuts cuts_B22_67843))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67907.desc 72391 67907 64 Z3Tree.Checks.B22_67907.chunk_checked hfree) (csem_of_cuts cuts_B22_67907))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_67971.desc 72391 67971 64 Z3Tree.Checks.B22_67971.chunk_checked hfree) (csem_of_cuts cuts_B22_67971))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_68035.desc 72391 68035 64 Z3Tree.Checks.B22_68035.chunk_checked hfree) (csem_of_cuts cuts_B22_68035))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B22_68099.desc 72391 68099 64 Z3Tree.Checks.B22_68099.chunk_checked hfree) (csem_of_cuts cuts_B22_68099))
    (bsem_mk (psem_of_all Z3Tree.Checks.B22_68163.desc 72391 68163 24 Z3Tree.Checks.B22_68163.chunk_checked hfree) (csem_of_cuts cuts_B22_68163)))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB23_3
