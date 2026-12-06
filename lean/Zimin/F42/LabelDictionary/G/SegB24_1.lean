import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B23_69755
import Zimin.F42.Z3Tree.Checks.B23_69819
import Zimin.F42.Z3Tree.Checks.B23_69883
import Zimin.F42.Z3Tree.Checks.B23_69947
import Zimin.F42.Z3Tree.Checks.B23_70011
import Zimin.F42.Z3Tree.Checks.B23_70075
import Zimin.F42.Z3Tree.Checks.B23_70139
import Zimin.F42.Z3Tree.Checks.B23_70203
import Zimin.F42.Z3Tree.Checks.B23_70267
import Zimin.F42.Z3Tree.Checks.B23_70331
import Zimin.F42.Z3Tree.Checks.B23_70395
import Zimin.F42.Z3Tree.Checks.B23_70459
import Zimin.F42.Z3Tree.Checks.B23_70523
import Zimin.F42.Z3Tree.Checks.B23_70587
import Zimin.F42.Z3Tree.Checks.B23_70651
import Zimin.F42.Z3Tree.Checks.B23_70715
import Zimin.F42.Z3Tree.Checks.B23_70779
import Zimin.F42.Z3Tree.Checks.B23_70843
import Zimin.F42.Z3Tree.Checks.B23_70907
import Zimin.F42.Z3Tree.Checks.B23_70971
import Zimin.F42.Z3Tree.Checks.B23_71035
import Zimin.F42.Z3Tree.Checks.B23_71099
import Zimin.F42.Z3Tree.Checks.B23_71163
import Zimin.F42.Z3Tree.Checks.B23_71227

/-!
# Boundary and dictionary — G.SegB24_1: the check (C) and the pairs of the group SegB24_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 69755 … 71290, 2118 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB24_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B23_69755 : (List.range' 69755 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69755.desc k)) = true := by decide +kernel
theorem cuts_B23_69819 : (List.range' 69819 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69819.desc k)) = true := by decide +kernel
theorem cuts_B23_69883 : (List.range' 69883 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69883.desc k)) = true := by decide +kernel
theorem cuts_B23_69947 : (List.range' 69947 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_69947.desc k)) = true := by decide +kernel
theorem cuts_B23_70011 : (List.range' 70011 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70011.desc k)) = true := by decide +kernel
theorem cuts_B23_70075 : (List.range' 70075 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70075.desc k)) = true := by decide +kernel
theorem cuts_B23_70139 : (List.range' 70139 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70139.desc k)) = true := by decide +kernel
theorem cuts_B23_70203 : (List.range' 70203 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70203.desc k)) = true := by decide +kernel
theorem cuts_B23_70267 : (List.range' 70267 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70267.desc k)) = true := by decide +kernel
theorem cuts_B23_70331 : (List.range' 70331 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70331.desc k)) = true := by decide +kernel
theorem cuts_B23_70395 : (List.range' 70395 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70395.desc k)) = true := by decide +kernel
theorem cuts_B23_70459 : (List.range' 70459 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70459.desc k)) = true := by decide +kernel
theorem cuts_B23_70523 : (List.range' 70523 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70523.desc k)) = true := by decide +kernel
theorem cuts_B23_70587 : (List.range' 70587 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70587.desc k)) = true := by decide +kernel
theorem cuts_B23_70651 : (List.range' 70651 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70651.desc k)) = true := by decide +kernel
theorem cuts_B23_70715 : (List.range' 70715 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70715.desc k)) = true := by decide +kernel
theorem cuts_B23_70779 : (List.range' 70779 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70779.desc k)) = true := by decide +kernel
theorem cuts_B23_70843 : (List.range' 70843 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70843.desc k)) = true := by decide +kernel
theorem cuts_B23_70907 : (List.range' 70907 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70907.desc k)) = true := by decide +kernel
theorem cuts_B23_70971 : (List.range' 70971 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_70971.desc k)) = true := by decide +kernel
theorem cuts_B23_71035 : (List.range' 71035 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71035.desc k)) = true := by decide +kernel
theorem cuts_B23_71099 : (List.range' 71099 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71099.desc k)) = true := by decide +kernel
theorem cuts_B23_71163 : (List.range' 71163 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71163.desc k)) = true := by decide +kernel
theorem cuts_B23_71227 : (List.range' 71227 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B23_71227.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B23_69755.desc 69755 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69819.desc 69819 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69883.desc 69883 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_69947.desc 69947 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70011.desc 70011 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70075.desc 70075 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70139.desc 70139 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70203.desc 70203 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70267.desc 70267 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70331.desc 70331 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70395.desc 70395 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70459.desc 70459 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70523.desc 70523 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70587.desc 70587 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70651.desc 70651 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70715.desc 70715 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70779.desc 70779 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70843.desc 70843 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70907.desc 70907 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_70971.desc 70971 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71035.desc 71035 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71099.desc 71099 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71163.desc 71163 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B23_71227.desc 71227 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 69755 71291 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69755.desc 75037 69755 64 Z3Tree.Checks.B23_69755.chunk_checked hfree) (csem_of_cuts cuts_B23_69755))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69819.desc 75037 69819 64 Z3Tree.Checks.B23_69819.chunk_checked hfree) (csem_of_cuts cuts_B23_69819))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69883.desc 75037 69883 64 Z3Tree.Checks.B23_69883.chunk_checked hfree) (csem_of_cuts cuts_B23_69883))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_69947.desc 75037 69947 64 Z3Tree.Checks.B23_69947.chunk_checked hfree) (csem_of_cuts cuts_B23_69947))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70011.desc 75037 70011 64 Z3Tree.Checks.B23_70011.chunk_checked hfree) (csem_of_cuts cuts_B23_70011))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70075.desc 75037 70075 64 Z3Tree.Checks.B23_70075.chunk_checked hfree) (csem_of_cuts cuts_B23_70075))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70139.desc 75037 70139 64 Z3Tree.Checks.B23_70139.chunk_checked hfree) (csem_of_cuts cuts_B23_70139))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70203.desc 75037 70203 64 Z3Tree.Checks.B23_70203.chunk_checked hfree) (csem_of_cuts cuts_B23_70203))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70267.desc 75037 70267 64 Z3Tree.Checks.B23_70267.chunk_checked hfree) (csem_of_cuts cuts_B23_70267))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70331.desc 75037 70331 64 Z3Tree.Checks.B23_70331.chunk_checked hfree) (csem_of_cuts cuts_B23_70331))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70395.desc 75037 70395 64 Z3Tree.Checks.B23_70395.chunk_checked hfree) (csem_of_cuts cuts_B23_70395))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70459.desc 75037 70459 64 Z3Tree.Checks.B23_70459.chunk_checked hfree) (csem_of_cuts cuts_B23_70459))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70523.desc 75037 70523 64 Z3Tree.Checks.B23_70523.chunk_checked hfree) (csem_of_cuts cuts_B23_70523))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70587.desc 75037 70587 64 Z3Tree.Checks.B23_70587.chunk_checked hfree) (csem_of_cuts cuts_B23_70587))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70651.desc 75037 70651 64 Z3Tree.Checks.B23_70651.chunk_checked hfree) (csem_of_cuts cuts_B23_70651))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70715.desc 75037 70715 64 Z3Tree.Checks.B23_70715.chunk_checked hfree) (csem_of_cuts cuts_B23_70715))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70779.desc 75037 70779 64 Z3Tree.Checks.B23_70779.chunk_checked hfree) (csem_of_cuts cuts_B23_70779))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70843.desc 75037 70843 64 Z3Tree.Checks.B23_70843.chunk_checked hfree) (csem_of_cuts cuts_B23_70843))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70907.desc 75037 70907 64 Z3Tree.Checks.B23_70907.chunk_checked hfree) (csem_of_cuts cuts_B23_70907))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_70971.desc 75037 70971 64 Z3Tree.Checks.B23_70971.chunk_checked hfree) (csem_of_cuts cuts_B23_70971))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71035.desc 75037 71035 64 Z3Tree.Checks.B23_71035.chunk_checked hfree) (csem_of_cuts cuts_B23_71035))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71099.desc 75037 71099 64 Z3Tree.Checks.B23_71099.chunk_checked hfree) (csem_of_cuts cuts_B23_71099))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B23_71163.desc 75037 71163 64 Z3Tree.Checks.B23_71163.chunk_checked hfree) (csem_of_cuts cuts_B23_71163))
    (bsem_mk (psem_of_all Z3Tree.Checks.B23_71227.desc 75037 71227 64 Z3Tree.Checks.B23_71227.chunk_checked hfree) (csem_of_cuts cuts_B23_71227))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB24_1
