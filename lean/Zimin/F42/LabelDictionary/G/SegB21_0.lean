import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B20_46291
import Zimin.F42.Z3Tree.Checks.B20_46355
import Zimin.F42.Z3Tree.Checks.B20_46419
import Zimin.F42.Z3Tree.Checks.B20_46483
import Zimin.F42.Z3Tree.Checks.B20_46547
import Zimin.F42.Z3Tree.Checks.B20_46611
import Zimin.F42.Z3Tree.Checks.B20_46675
import Zimin.F42.Z3Tree.Checks.B20_46739
import Zimin.F42.Z3Tree.Checks.B20_46803
import Zimin.F42.Z3Tree.Checks.B20_46867
import Zimin.F42.Z3Tree.Checks.B20_46931
import Zimin.F42.Z3Tree.Checks.B20_46995
import Zimin.F42.Z3Tree.Checks.B20_47059
import Zimin.F42.Z3Tree.Checks.B20_47123
import Zimin.F42.Z3Tree.Checks.B20_47187
import Zimin.F42.Z3Tree.Checks.B20_47251
import Zimin.F42.Z3Tree.Checks.B20_47315
import Zimin.F42.Z3Tree.Checks.B20_47379
import Zimin.F42.Z3Tree.Checks.B20_47443
import Zimin.F42.Z3Tree.Checks.B20_47507
import Zimin.F42.Z3Tree.Checks.B20_47571
import Zimin.F42.Z3Tree.Checks.B20_47635
import Zimin.F42.Z3Tree.Checks.B20_47699
import Zimin.F42.Z3Tree.Checks.B20_47763

/-!
# Boundary and dictionary — G.SegB21_0: the check (C) and the pairs of the group SegB21_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 46291 … 47826, 1738 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB21_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B20_46291 : (List.range' 46291 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46291.desc k)) = true := by decide +kernel
theorem cuts_B20_46355 : (List.range' 46355 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46355.desc k)) = true := by decide +kernel
theorem cuts_B20_46419 : (List.range' 46419 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46419.desc k)) = true := by decide +kernel
theorem cuts_B20_46483 : (List.range' 46483 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46483.desc k)) = true := by decide +kernel
theorem cuts_B20_46547 : (List.range' 46547 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46547.desc k)) = true := by decide +kernel
theorem cuts_B20_46611 : (List.range' 46611 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46611.desc k)) = true := by decide +kernel
theorem cuts_B20_46675 : (List.range' 46675 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46675.desc k)) = true := by decide +kernel
theorem cuts_B20_46739 : (List.range' 46739 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46739.desc k)) = true := by decide +kernel
theorem cuts_B20_46803 : (List.range' 46803 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46803.desc k)) = true := by decide +kernel
theorem cuts_B20_46867 : (List.range' 46867 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46867.desc k)) = true := by decide +kernel
theorem cuts_B20_46931 : (List.range' 46931 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46931.desc k)) = true := by decide +kernel
theorem cuts_B20_46995 : (List.range' 46995 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_46995.desc k)) = true := by decide +kernel
theorem cuts_B20_47059 : (List.range' 47059 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47059.desc k)) = true := by decide +kernel
theorem cuts_B20_47123 : (List.range' 47123 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47123.desc k)) = true := by decide +kernel
theorem cuts_B20_47187 : (List.range' 47187 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47187.desc k)) = true := by decide +kernel
theorem cuts_B20_47251 : (List.range' 47251 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47251.desc k)) = true := by decide +kernel
theorem cuts_B20_47315 : (List.range' 47315 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47315.desc k)) = true := by decide +kernel
theorem cuts_B20_47379 : (List.range' 47379 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47379.desc k)) = true := by decide +kernel
theorem cuts_B20_47443 : (List.range' 47443 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47443.desc k)) = true := by decide +kernel
theorem cuts_B20_47507 : (List.range' 47507 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47507.desc k)) = true := by decide +kernel
theorem cuts_B20_47571 : (List.range' 47571 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47571.desc k)) = true := by decide +kernel
theorem cuts_B20_47635 : (List.range' 47635 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47635.desc k)) = true := by decide +kernel
theorem cuts_B20_47699 : (List.range' 47699 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47699.desc k)) = true := by decide +kernel
theorem cuts_B20_47763 : (List.range' 47763 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_47763.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B20_46291.desc 46291 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46355.desc 46355 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46419.desc 46419 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46483.desc 46483 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46547.desc 46547 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46611.desc 46611 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46675.desc 46675 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46739.desc 46739 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46803.desc 46803 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46867.desc 46867 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46931.desc 46931 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_46995.desc 46995 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47059.desc 47059 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47123.desc 47123 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47187.desc 47187 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47251.desc 47251 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47315.desc 47315 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47379.desc 47379 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47443.desc 47443 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47507.desc 47507 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47571.desc 47571 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47635.desc 47635 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47699.desc 47699 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_47763.desc 47763 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 46291 47827 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46291.desc 62275 46291 64 Z3Tree.Checks.B20_46291.chunk_checked hfree) (csem_of_cuts cuts_B20_46291))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46355.desc 62275 46355 64 Z3Tree.Checks.B20_46355.chunk_checked hfree) (csem_of_cuts cuts_B20_46355))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46419.desc 62275 46419 64 Z3Tree.Checks.B20_46419.chunk_checked hfree) (csem_of_cuts cuts_B20_46419))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46483.desc 62275 46483 64 Z3Tree.Checks.B20_46483.chunk_checked hfree) (csem_of_cuts cuts_B20_46483))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46547.desc 62275 46547 64 Z3Tree.Checks.B20_46547.chunk_checked hfree) (csem_of_cuts cuts_B20_46547))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46611.desc 62275 46611 64 Z3Tree.Checks.B20_46611.chunk_checked hfree) (csem_of_cuts cuts_B20_46611))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46675.desc 62275 46675 64 Z3Tree.Checks.B20_46675.chunk_checked hfree) (csem_of_cuts cuts_B20_46675))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46739.desc 62275 46739 64 Z3Tree.Checks.B20_46739.chunk_checked hfree) (csem_of_cuts cuts_B20_46739))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46803.desc 62275 46803 64 Z3Tree.Checks.B20_46803.chunk_checked hfree) (csem_of_cuts cuts_B20_46803))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46867.desc 62275 46867 64 Z3Tree.Checks.B20_46867.chunk_checked hfree) (csem_of_cuts cuts_B20_46867))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46931.desc 62275 46931 64 Z3Tree.Checks.B20_46931.chunk_checked hfree) (csem_of_cuts cuts_B20_46931))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_46995.desc 62275 46995 64 Z3Tree.Checks.B20_46995.chunk_checked hfree) (csem_of_cuts cuts_B20_46995))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47059.desc 62275 47059 64 Z3Tree.Checks.B20_47059.chunk_checked hfree) (csem_of_cuts cuts_B20_47059))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47123.desc 62275 47123 64 Z3Tree.Checks.B20_47123.chunk_checked hfree) (csem_of_cuts cuts_B20_47123))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47187.desc 62275 47187 64 Z3Tree.Checks.B20_47187.chunk_checked hfree) (csem_of_cuts cuts_B20_47187))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47251.desc 62275 47251 64 Z3Tree.Checks.B20_47251.chunk_checked hfree) (csem_of_cuts cuts_B20_47251))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47315.desc 62275 47315 64 Z3Tree.Checks.B20_47315.chunk_checked hfree) (csem_of_cuts cuts_B20_47315))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47379.desc 62275 47379 64 Z3Tree.Checks.B20_47379.chunk_checked hfree) (csem_of_cuts cuts_B20_47379))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47443.desc 62275 47443 64 Z3Tree.Checks.B20_47443.chunk_checked hfree) (csem_of_cuts cuts_B20_47443))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47507.desc 62275 47507 64 Z3Tree.Checks.B20_47507.chunk_checked hfree) (csem_of_cuts cuts_B20_47507))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47571.desc 62275 47571 64 Z3Tree.Checks.B20_47571.chunk_checked hfree) (csem_of_cuts cuts_B20_47571))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47635.desc 62275 47635 64 Z3Tree.Checks.B20_47635.chunk_checked hfree) (csem_of_cuts cuts_B20_47635))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_47699.desc 62275 47699 64 Z3Tree.Checks.B20_47699.chunk_checked hfree) (csem_of_cuts cuts_B20_47699))
    (bsem_mk (psem_of_all Z3Tree.Checks.B20_47763.desc 62275 47763 64 Z3Tree.Checks.B20_47763.chunk_checked hfree) (csem_of_cuts cuts_B20_47763))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB21_0
