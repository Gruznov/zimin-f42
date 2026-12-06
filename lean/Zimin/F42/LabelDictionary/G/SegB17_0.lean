import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B16_15115
import Zimin.F42.Z3Tree.Checks.B16_15243
import Zimin.F42.Z3Tree.Checks.B16_15371
import Zimin.F42.Z3Tree.Checks.B16_15499
import Zimin.F42.Z3Tree.Checks.B16_15627
import Zimin.F42.Z3Tree.Checks.B16_15755
import Zimin.F42.Z3Tree.Checks.B16_15883
import Zimin.F42.Z3Tree.Checks.B16_16011
import Zimin.F42.Z3Tree.Checks.B16_16139
import Zimin.F42.Z3Tree.Checks.B16_16267
import Zimin.F42.Z3Tree.Checks.B16_16395
import Zimin.F42.Z3Tree.Checks.B16_16523
import Zimin.F42.Z3Tree.Checks.B16_16651
import Zimin.F42.Z3Tree.Checks.B16_16779
import Zimin.F42.Z3Tree.Checks.B16_16907
import Zimin.F42.Z3Tree.Checks.B16_17035
import Zimin.F42.Z3Tree.Checks.B16_17163
import Zimin.F42.Z3Tree.Checks.B16_17291
import Zimin.F42.Z3Tree.Checks.B16_17419
import Zimin.F42.Z3Tree.Checks.B16_17547
import Zimin.F42.Z3Tree.Checks.B16_17675
import Zimin.F42.Z3Tree.Checks.B16_17803
import Zimin.F42.Z3Tree.Checks.B16_17931
import Zimin.F42.Z3Tree.Checks.B16_18059

/-!
# Boundary and dictionary — G.SegB17_0: the check (C) and the pairs of the group SegB17_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 15115 … 18186, 2435 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB17_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B16_15115 : (List.range' 15115 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_15115.desc k)) = true := by decide +kernel
theorem cuts_B16_15243 : (List.range' 15243 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_15243.desc k)) = true := by decide +kernel
theorem cuts_B16_15371 : (List.range' 15371 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_15371.desc k)) = true := by decide +kernel
theorem cuts_B16_15499 : (List.range' 15499 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_15499.desc k)) = true := by decide +kernel
theorem cuts_B16_15627 : (List.range' 15627 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_15627.desc k)) = true := by decide +kernel
theorem cuts_B16_15755 : (List.range' 15755 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_15755.desc k)) = true := by decide +kernel
theorem cuts_B16_15883 : (List.range' 15883 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_15883.desc k)) = true := by decide +kernel
theorem cuts_B16_16011 : (List.range' 16011 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16011.desc k)) = true := by decide +kernel
theorem cuts_B16_16139 : (List.range' 16139 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16139.desc k)) = true := by decide +kernel
theorem cuts_B16_16267 : (List.range' 16267 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16267.desc k)) = true := by decide +kernel
theorem cuts_B16_16395 : (List.range' 16395 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16395.desc k)) = true := by decide +kernel
theorem cuts_B16_16523 : (List.range' 16523 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16523.desc k)) = true := by decide +kernel
theorem cuts_B16_16651 : (List.range' 16651 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16651.desc k)) = true := by decide +kernel
theorem cuts_B16_16779 : (List.range' 16779 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16779.desc k)) = true := by decide +kernel
theorem cuts_B16_16907 : (List.range' 16907 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_16907.desc k)) = true := by decide +kernel
theorem cuts_B16_17035 : (List.range' 17035 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17035.desc k)) = true := by decide +kernel
theorem cuts_B16_17163 : (List.range' 17163 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17163.desc k)) = true := by decide +kernel
theorem cuts_B16_17291 : (List.range' 17291 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17291.desc k)) = true := by decide +kernel
theorem cuts_B16_17419 : (List.range' 17419 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17419.desc k)) = true := by decide +kernel
theorem cuts_B16_17547 : (List.range' 17547 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17547.desc k)) = true := by decide +kernel
theorem cuts_B16_17675 : (List.range' 17675 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17675.desc k)) = true := by decide +kernel
theorem cuts_B16_17803 : (List.range' 17803 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17803.desc k)) = true := by decide +kernel
theorem cuts_B16_17931 : (List.range' 17931 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_17931.desc k)) = true := by decide +kernel
theorem cuts_B16_18059 : (List.range' 18059 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_18059.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B16_15115.desc 15115 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_15243.desc 15243 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_15371.desc 15371 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_15499.desc 15499 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_15627.desc 15627 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_15755.desc 15755 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_15883.desc 15883 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16011.desc 16011 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16139.desc 16139 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16267.desc 16267 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16395.desc 16395 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16523.desc 16523 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16651.desc 16651 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16779.desc 16779 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_16907.desc 16907 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17035.desc 17035 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17163.desc 17163 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17291.desc 17291 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17419.desc 17419 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17547.desc 17547 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17675.desc 17675 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17803.desc 17803 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_17931.desc 17931 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B16_18059.desc 18059 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 15115 18187 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_15115.desc 28897 15115 128 Z3Tree.Checks.B16_15115.chunk_checked hfree) (csem_of_cuts cuts_B16_15115))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_15243.desc 28897 15243 128 Z3Tree.Checks.B16_15243.chunk_checked hfree) (csem_of_cuts cuts_B16_15243))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_15371.desc 28897 15371 128 Z3Tree.Checks.B16_15371.chunk_checked hfree) (csem_of_cuts cuts_B16_15371))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_15499.desc 28897 15499 128 Z3Tree.Checks.B16_15499.chunk_checked hfree) (csem_of_cuts cuts_B16_15499))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_15627.desc 28897 15627 128 Z3Tree.Checks.B16_15627.chunk_checked hfree) (csem_of_cuts cuts_B16_15627))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_15755.desc 28897 15755 128 Z3Tree.Checks.B16_15755.chunk_checked hfree) (csem_of_cuts cuts_B16_15755))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_15883.desc 28897 15883 128 Z3Tree.Checks.B16_15883.chunk_checked hfree) (csem_of_cuts cuts_B16_15883))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16011.desc 28897 16011 128 Z3Tree.Checks.B16_16011.chunk_checked hfree) (csem_of_cuts cuts_B16_16011))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16139.desc 28897 16139 128 Z3Tree.Checks.B16_16139.chunk_checked hfree) (csem_of_cuts cuts_B16_16139))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16267.desc 28897 16267 128 Z3Tree.Checks.B16_16267.chunk_checked hfree) (csem_of_cuts cuts_B16_16267))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16395.desc 28897 16395 128 Z3Tree.Checks.B16_16395.chunk_checked hfree) (csem_of_cuts cuts_B16_16395))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16523.desc 28897 16523 128 Z3Tree.Checks.B16_16523.chunk_checked hfree) (csem_of_cuts cuts_B16_16523))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16651.desc 28897 16651 128 Z3Tree.Checks.B16_16651.chunk_checked hfree) (csem_of_cuts cuts_B16_16651))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16779.desc 28897 16779 128 Z3Tree.Checks.B16_16779.chunk_checked hfree) (csem_of_cuts cuts_B16_16779))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_16907.desc 28897 16907 128 Z3Tree.Checks.B16_16907.chunk_checked hfree) (csem_of_cuts cuts_B16_16907))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17035.desc 28897 17035 128 Z3Tree.Checks.B16_17035.chunk_checked hfree) (csem_of_cuts cuts_B16_17035))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17163.desc 28897 17163 128 Z3Tree.Checks.B16_17163.chunk_checked hfree) (csem_of_cuts cuts_B16_17163))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17291.desc 28897 17291 128 Z3Tree.Checks.B16_17291.chunk_checked hfree) (csem_of_cuts cuts_B16_17291))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17419.desc 28897 17419 128 Z3Tree.Checks.B16_17419.chunk_checked hfree) (csem_of_cuts cuts_B16_17419))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17547.desc 28897 17547 128 Z3Tree.Checks.B16_17547.chunk_checked hfree) (csem_of_cuts cuts_B16_17547))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17675.desc 28897 17675 128 Z3Tree.Checks.B16_17675.chunk_checked hfree) (csem_of_cuts cuts_B16_17675))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17803.desc 28897 17803 128 Z3Tree.Checks.B16_17803.chunk_checked hfree) (csem_of_cuts cuts_B16_17803))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B16_17931.desc 28897 17931 128 Z3Tree.Checks.B16_17931.chunk_checked hfree) (csem_of_cuts cuts_B16_17931))
    (bsem_mk (psem_of_all Z3Tree.Checks.B16_18059.desc 28897 18059 128 Z3Tree.Checks.B16_18059.chunk_checked hfree) (csem_of_cuts cuts_B16_18059))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB17_0
