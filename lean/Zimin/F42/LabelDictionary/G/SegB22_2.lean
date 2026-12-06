import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B21_57883
import Zimin.F42.Z3Tree.Checks.B21_57947
import Zimin.F42.Z3Tree.Checks.B21_58011
import Zimin.F42.Z3Tree.Checks.B21_58075
import Zimin.F42.Z3Tree.Checks.B21_58139
import Zimin.F42.Z3Tree.Checks.B21_58203
import Zimin.F42.Z3Tree.Checks.B21_58267
import Zimin.F42.Z3Tree.Checks.B21_58331
import Zimin.F42.Z3Tree.Checks.B21_58395
import Zimin.F42.Z3Tree.Checks.B21_58459
import Zimin.F42.Z3Tree.Checks.B21_58523
import Zimin.F42.Z3Tree.Checks.B21_58587
import Zimin.F42.Z3Tree.Checks.B21_58651
import Zimin.F42.Z3Tree.Checks.B21_58715
import Zimin.F42.Z3Tree.Checks.B21_58779
import Zimin.F42.Z3Tree.Checks.B21_58843
import Zimin.F42.Z3Tree.Checks.B21_58907
import Zimin.F42.Z3Tree.Checks.B21_58971
import Zimin.F42.Z3Tree.Checks.B21_59035
import Zimin.F42.Z3Tree.Checks.B21_59099
import Zimin.F42.Z3Tree.Checks.B21_59163
import Zimin.F42.Z3Tree.Checks.B21_59227
import Zimin.F42.Z3Tree.Checks.B21_59291
import Zimin.F42.Z3Tree.Checks.B21_59355

/-!
# Boundary and dictionary — G.SegB22_2: the check (C) and the pairs of the group SegB22_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 57883 … 59418, 1875 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB22_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B21_57883 : (List.range' 57883 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57883.desc k)) = true := by decide +kernel
theorem cuts_B21_57947 : (List.range' 57947 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57947.desc k)) = true := by decide +kernel
theorem cuts_B21_58011 : (List.range' 58011 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58011.desc k)) = true := by decide +kernel
theorem cuts_B21_58075 : (List.range' 58075 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58075.desc k)) = true := by decide +kernel
theorem cuts_B21_58139 : (List.range' 58139 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58139.desc k)) = true := by decide +kernel
theorem cuts_B21_58203 : (List.range' 58203 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58203.desc k)) = true := by decide +kernel
theorem cuts_B21_58267 : (List.range' 58267 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58267.desc k)) = true := by decide +kernel
theorem cuts_B21_58331 : (List.range' 58331 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58331.desc k)) = true := by decide +kernel
theorem cuts_B21_58395 : (List.range' 58395 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58395.desc k)) = true := by decide +kernel
theorem cuts_B21_58459 : (List.range' 58459 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58459.desc k)) = true := by decide +kernel
theorem cuts_B21_58523 : (List.range' 58523 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58523.desc k)) = true := by decide +kernel
theorem cuts_B21_58587 : (List.range' 58587 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58587.desc k)) = true := by decide +kernel
theorem cuts_B21_58651 : (List.range' 58651 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58651.desc k)) = true := by decide +kernel
theorem cuts_B21_58715 : (List.range' 58715 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58715.desc k)) = true := by decide +kernel
theorem cuts_B21_58779 : (List.range' 58779 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58779.desc k)) = true := by decide +kernel
theorem cuts_B21_58843 : (List.range' 58843 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58843.desc k)) = true := by decide +kernel
theorem cuts_B21_58907 : (List.range' 58907 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58907.desc k)) = true := by decide +kernel
theorem cuts_B21_58971 : (List.range' 58971 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_58971.desc k)) = true := by decide +kernel
theorem cuts_B21_59035 : (List.range' 59035 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59035.desc k)) = true := by decide +kernel
theorem cuts_B21_59099 : (List.range' 59099 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59099.desc k)) = true := by decide +kernel
theorem cuts_B21_59163 : (List.range' 59163 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59163.desc k)) = true := by decide +kernel
theorem cuts_B21_59227 : (List.range' 59227 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59227.desc k)) = true := by decide +kernel
theorem cuts_B21_59291 : (List.range' 59291 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59291.desc k)) = true := by decide +kernel
theorem cuts_B21_59355 : (List.range' 59355 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_59355.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B21_57883.desc 57883 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57947.desc 57947 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58011.desc 58011 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58075.desc 58075 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58139.desc 58139 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58203.desc 58203 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58267.desc 58267 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58331.desc 58331 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58395.desc 58395 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58459.desc 58459 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58523.desc 58523 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58587.desc 58587 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58651.desc 58651 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58715.desc 58715 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58779.desc 58779 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58843.desc 58843 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58907.desc 58907 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_58971.desc 58971 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59035.desc 59035 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59099.desc 59099 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59163.desc 59163 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59227.desc 59227 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59291.desc 59291 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_59355.desc 59355 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 57883 59419 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57883.desc 68187 57883 64 Z3Tree.Checks.B21_57883.chunk_checked hfree) (csem_of_cuts cuts_B21_57883))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57947.desc 68187 57947 64 Z3Tree.Checks.B21_57947.chunk_checked hfree) (csem_of_cuts cuts_B21_57947))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58011.desc 68187 58011 64 Z3Tree.Checks.B21_58011.chunk_checked hfree) (csem_of_cuts cuts_B21_58011))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58075.desc 68187 58075 64 Z3Tree.Checks.B21_58075.chunk_checked hfree) (csem_of_cuts cuts_B21_58075))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58139.desc 68187 58139 64 Z3Tree.Checks.B21_58139.chunk_checked hfree) (csem_of_cuts cuts_B21_58139))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58203.desc 68187 58203 64 Z3Tree.Checks.B21_58203.chunk_checked hfree) (csem_of_cuts cuts_B21_58203))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58267.desc 68187 58267 64 Z3Tree.Checks.B21_58267.chunk_checked hfree) (csem_of_cuts cuts_B21_58267))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58331.desc 68187 58331 64 Z3Tree.Checks.B21_58331.chunk_checked hfree) (csem_of_cuts cuts_B21_58331))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58395.desc 68187 58395 64 Z3Tree.Checks.B21_58395.chunk_checked hfree) (csem_of_cuts cuts_B21_58395))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58459.desc 68187 58459 64 Z3Tree.Checks.B21_58459.chunk_checked hfree) (csem_of_cuts cuts_B21_58459))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58523.desc 68187 58523 64 Z3Tree.Checks.B21_58523.chunk_checked hfree) (csem_of_cuts cuts_B21_58523))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58587.desc 68187 58587 64 Z3Tree.Checks.B21_58587.chunk_checked hfree) (csem_of_cuts cuts_B21_58587))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58651.desc 68187 58651 64 Z3Tree.Checks.B21_58651.chunk_checked hfree) (csem_of_cuts cuts_B21_58651))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58715.desc 68187 58715 64 Z3Tree.Checks.B21_58715.chunk_checked hfree) (csem_of_cuts cuts_B21_58715))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58779.desc 68187 58779 64 Z3Tree.Checks.B21_58779.chunk_checked hfree) (csem_of_cuts cuts_B21_58779))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58843.desc 68187 58843 64 Z3Tree.Checks.B21_58843.chunk_checked hfree) (csem_of_cuts cuts_B21_58843))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58907.desc 68187 58907 64 Z3Tree.Checks.B21_58907.chunk_checked hfree) (csem_of_cuts cuts_B21_58907))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_58971.desc 68187 58971 64 Z3Tree.Checks.B21_58971.chunk_checked hfree) (csem_of_cuts cuts_B21_58971))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59035.desc 68187 59035 64 Z3Tree.Checks.B21_59035.chunk_checked hfree) (csem_of_cuts cuts_B21_59035))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59099.desc 68187 59099 64 Z3Tree.Checks.B21_59099.chunk_checked hfree) (csem_of_cuts cuts_B21_59099))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59163.desc 68187 59163 64 Z3Tree.Checks.B21_59163.chunk_checked hfree) (csem_of_cuts cuts_B21_59163))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59227.desc 68187 59227 64 Z3Tree.Checks.B21_59227.chunk_checked hfree) (csem_of_cuts cuts_B21_59227))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_59291.desc 68187 59291 64 Z3Tree.Checks.B21_59291.chunk_checked hfree) (csem_of_cuts cuts_B21_59291))
    (bsem_mk (psem_of_all Z3Tree.Checks.B21_59355.desc 68187 59355 64 Z3Tree.Checks.B21_59355.chunk_checked hfree) (csem_of_cuts cuts_B21_59355))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB22_2
