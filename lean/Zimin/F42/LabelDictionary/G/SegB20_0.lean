import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Full.Checks.Branch20
import Zimin.F42.Z3Tree.Checks.B19_37475
import Zimin.F42.Z3Tree.Checks.B19_37603
import Zimin.F42.Z3Tree.Checks.B19_37731
import Zimin.F42.Z3Tree.Checks.B19_37859
import Zimin.F42.Z3Tree.Checks.B19_37987
import Zimin.F42.Z3Tree.Checks.B19_38115
import Zimin.F42.Z3Tree.Checks.B19_38243
import Zimin.F42.Z3Tree.Checks.B19_38371
import Zimin.F42.Z3Tree.Checks.B19_38499
import Zimin.F42.Z3Tree.Checks.B19_38627
import Zimin.F42.Z3Tree.Checks.B19_38755
import Zimin.F42.Z3Tree.Checks.B19_38883
import Zimin.F42.Z3Tree.Checks.B19_39011
import Zimin.F42.Z3Tree.Checks.B19_39139
import Zimin.F42.Z3Tree.Checks.B19_39267
import Zimin.F42.Z3Tree.Checks.B19_39395
import Zimin.F42.Z3Tree.Checks.B19_39523
import Zimin.F42.Z3Tree.Checks.B19_39651
import Zimin.F42.Z3Tree.Checks.B19_39779
import Zimin.F42.Z3Tree.Checks.B19_39907
import Zimin.F42.Z3Tree.Checks.B19_40035
import Zimin.F42.Z3Tree.Checks.B19_40163
import Zimin.F42.Z3Tree.Checks.B19_40291
import Zimin.F42.Z3Tree.Checks.B19_40419

/-!
# Boundary and dictionary — G.SegB20_0: the check (C) and the pairs of the group SegB20_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. The
check module `Branch20` enters through `psem_of_brOkKN`. 25 pieces, IDs 37411 … 40546, 3229 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB20_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_Branch20 : (List.range' 37411 64).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_B19_37475 : (List.range' 37475 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_37475.desc k)) = true := by decide +kernel
theorem cuts_B19_37603 : (List.range' 37603 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_37603.desc k)) = true := by decide +kernel
theorem cuts_B19_37731 : (List.range' 37731 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_37731.desc k)) = true := by decide +kernel
theorem cuts_B19_37859 : (List.range' 37859 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_37859.desc k)) = true := by decide +kernel
theorem cuts_B19_37987 : (List.range' 37987 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_37987.desc k)) = true := by decide +kernel
theorem cuts_B19_38115 : (List.range' 38115 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_38115.desc k)) = true := by decide +kernel
theorem cuts_B19_38243 : (List.range' 38243 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_38243.desc k)) = true := by decide +kernel
theorem cuts_B19_38371 : (List.range' 38371 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_38371.desc k)) = true := by decide +kernel
theorem cuts_B19_38499 : (List.range' 38499 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_38499.desc k)) = true := by decide +kernel
theorem cuts_B19_38627 : (List.range' 38627 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_38627.desc k)) = true := by decide +kernel
theorem cuts_B19_38755 : (List.range' 38755 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_38755.desc k)) = true := by decide +kernel
theorem cuts_B19_38883 : (List.range' 38883 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_38883.desc k)) = true := by decide +kernel
theorem cuts_B19_39011 : (List.range' 39011 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39011.desc k)) = true := by decide +kernel
theorem cuts_B19_39139 : (List.range' 39139 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39139.desc k)) = true := by decide +kernel
theorem cuts_B19_39267 : (List.range' 39267 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39267.desc k)) = true := by decide +kernel
theorem cuts_B19_39395 : (List.range' 39395 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39395.desc k)) = true := by decide +kernel
theorem cuts_B19_39523 : (List.range' 39523 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39523.desc k)) = true := by decide +kernel
theorem cuts_B19_39651 : (List.range' 39651 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39651.desc k)) = true := by decide +kernel
theorem cuts_B19_39779 : (List.range' 39779 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39779.desc k)) = true := by decide +kernel
theorem cuts_B19_39907 : (List.range' 39907 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_39907.desc k)) = true := by decide +kernel
theorem cuts_B19_40035 : (List.range' 40035 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40035.desc k)) = true := by decide +kernel
theorem cuts_B19_40163 : (List.range' 40163 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40163.desc k)) = true := by decide +kernel
theorem cuts_B19_40291 : (List.range' 40291 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40291.desc k)) = true := by decide +kernel
theorem cuts_B19_40419 : (List.range' 40419 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B19_40419.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 br3N 37411 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_37475.desc 37475 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_37603.desc 37603 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_37731.desc 37731 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_37859.desc 37859 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_37987.desc 37987 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_38115.desc 38115 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_38243.desc 38243 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_38371.desc 38371 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_38499.desc 38499 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_38627.desc 38627 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_38755.desc 38755 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_38883.desc 38883 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39011.desc 39011 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39139.desc 39139 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39267.desc 39267 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39395.desc 39395 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39523.desc 39523 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39651.desc 39651 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39779.desc 39779 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_39907.desc 39907 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_40035.desc 40035 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_40163.desc 40163 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_40291.desc 40291 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B19_40419.desc 40419 128))))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 37411 40547 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 54811 37411 64 Z3Full.Checks.Branch20.chunk_checked hfree) (csem_of_cuts cuts_Branch20))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_37475.desc 54811 37475 128 Z3Tree.Checks.B19_37475.chunk_checked hfree) (csem_of_cuts cuts_B19_37475))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_37603.desc 54811 37603 128 Z3Tree.Checks.B19_37603.chunk_checked hfree) (csem_of_cuts cuts_B19_37603))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_37731.desc 54811 37731 128 Z3Tree.Checks.B19_37731.chunk_checked hfree) (csem_of_cuts cuts_B19_37731))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_37859.desc 54811 37859 128 Z3Tree.Checks.B19_37859.chunk_checked hfree) (csem_of_cuts cuts_B19_37859))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_37987.desc 54811 37987 128 Z3Tree.Checks.B19_37987.chunk_checked hfree) (csem_of_cuts cuts_B19_37987))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_38115.desc 54811 38115 128 Z3Tree.Checks.B19_38115.chunk_checked hfree) (csem_of_cuts cuts_B19_38115))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_38243.desc 54811 38243 128 Z3Tree.Checks.B19_38243.chunk_checked hfree) (csem_of_cuts cuts_B19_38243))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_38371.desc 54811 38371 128 Z3Tree.Checks.B19_38371.chunk_checked hfree) (csem_of_cuts cuts_B19_38371))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_38499.desc 54811 38499 128 Z3Tree.Checks.B19_38499.chunk_checked hfree) (csem_of_cuts cuts_B19_38499))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_38627.desc 54811 38627 128 Z3Tree.Checks.B19_38627.chunk_checked hfree) (csem_of_cuts cuts_B19_38627))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_38755.desc 54811 38755 128 Z3Tree.Checks.B19_38755.chunk_checked hfree) (csem_of_cuts cuts_B19_38755))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_38883.desc 54811 38883 128 Z3Tree.Checks.B19_38883.chunk_checked hfree) (csem_of_cuts cuts_B19_38883))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39011.desc 54811 39011 128 Z3Tree.Checks.B19_39011.chunk_checked hfree) (csem_of_cuts cuts_B19_39011))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39139.desc 54811 39139 128 Z3Tree.Checks.B19_39139.chunk_checked hfree) (csem_of_cuts cuts_B19_39139))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39267.desc 54811 39267 128 Z3Tree.Checks.B19_39267.chunk_checked hfree) (csem_of_cuts cuts_B19_39267))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39395.desc 54811 39395 128 Z3Tree.Checks.B19_39395.chunk_checked hfree) (csem_of_cuts cuts_B19_39395))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39523.desc 54811 39523 128 Z3Tree.Checks.B19_39523.chunk_checked hfree) (csem_of_cuts cuts_B19_39523))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39651.desc 54811 39651 128 Z3Tree.Checks.B19_39651.chunk_checked hfree) (csem_of_cuts cuts_B19_39651))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39779.desc 54811 39779 128 Z3Tree.Checks.B19_39779.chunk_checked hfree) (csem_of_cuts cuts_B19_39779))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_39907.desc 54811 39907 128 Z3Tree.Checks.B19_39907.chunk_checked hfree) (csem_of_cuts cuts_B19_39907))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_40035.desc 54811 40035 128 Z3Tree.Checks.B19_40035.chunk_checked hfree) (csem_of_cuts cuts_B19_40035))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_40163.desc 54811 40163 128 Z3Tree.Checks.B19_40163.chunk_checked hfree) (csem_of_cuts cuts_B19_40163))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B19_40291.desc 54811 40291 128 Z3Tree.Checks.B19_40291.chunk_checked hfree) (csem_of_cuts cuts_B19_40291))
    (bsem_mk (psem_of_all Z3Tree.Checks.B19_40419.desc 54811 40419 128 Z3Tree.Checks.B19_40419.chunk_checked hfree) (csem_of_cuts cuts_B19_40419)))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB20_0
