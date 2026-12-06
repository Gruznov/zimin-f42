import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B18_31969
import Zimin.F42.Z3Tree.Checks.B18_32097
import Zimin.F42.Z3Tree.Checks.B18_32225
import Zimin.F42.Z3Tree.Checks.B18_32353
import Zimin.F42.Z3Tree.Checks.B18_32481
import Zimin.F42.Z3Tree.Checks.B18_32609
import Zimin.F42.Z3Tree.Checks.B18_32737
import Zimin.F42.Z3Tree.Checks.B18_32865
import Zimin.F42.Z3Tree.Checks.B18_32993
import Zimin.F42.Z3Tree.Checks.B18_33121
import Zimin.F42.Z3Tree.Checks.B18_33249
import Zimin.F42.Z3Tree.Checks.B18_33377
import Zimin.F42.Z3Tree.Checks.B18_33505
import Zimin.F42.Z3Tree.Checks.B18_33633
import Zimin.F42.Z3Tree.Checks.B18_33761
import Zimin.F42.Z3Tree.Checks.B18_33889
import Zimin.F42.Z3Tree.Checks.B18_34017
import Zimin.F42.Z3Tree.Checks.B18_34145
import Zimin.F42.Z3Tree.Checks.B18_34273
import Zimin.F42.Z3Tree.Checks.B18_34401
import Zimin.F42.Z3Tree.Checks.B18_34529
import Zimin.F42.Z3Tree.Checks.B18_34657
import Zimin.F42.Z3Tree.Checks.B18_34785
import Zimin.F42.Z3Tree.Checks.B18_34913

/-!
# Boundary and dictionary — G.SegB19_1: the check (C) and the pairs of the group SegB19_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 31969 … 35040, 3001 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB19_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B18_31969 : (List.range' 31969 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31969.desc k)) = true := by decide +kernel
theorem cuts_B18_32097 : (List.range' 32097 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32097.desc k)) = true := by decide +kernel
theorem cuts_B18_32225 : (List.range' 32225 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32225.desc k)) = true := by decide +kernel
theorem cuts_B18_32353 : (List.range' 32353 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32353.desc k)) = true := by decide +kernel
theorem cuts_B18_32481 : (List.range' 32481 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32481.desc k)) = true := by decide +kernel
theorem cuts_B18_32609 : (List.range' 32609 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32609.desc k)) = true := by decide +kernel
theorem cuts_B18_32737 : (List.range' 32737 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32737.desc k)) = true := by decide +kernel
theorem cuts_B18_32865 : (List.range' 32865 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32865.desc k)) = true := by decide +kernel
theorem cuts_B18_32993 : (List.range' 32993 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_32993.desc k)) = true := by decide +kernel
theorem cuts_B18_33121 : (List.range' 33121 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_33121.desc k)) = true := by decide +kernel
theorem cuts_B18_33249 : (List.range' 33249 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_33249.desc k)) = true := by decide +kernel
theorem cuts_B18_33377 : (List.range' 33377 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_33377.desc k)) = true := by decide +kernel
theorem cuts_B18_33505 : (List.range' 33505 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_33505.desc k)) = true := by decide +kernel
theorem cuts_B18_33633 : (List.range' 33633 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_33633.desc k)) = true := by decide +kernel
theorem cuts_B18_33761 : (List.range' 33761 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_33761.desc k)) = true := by decide +kernel
theorem cuts_B18_33889 : (List.range' 33889 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_33889.desc k)) = true := by decide +kernel
theorem cuts_B18_34017 : (List.range' 34017 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34017.desc k)) = true := by decide +kernel
theorem cuts_B18_34145 : (List.range' 34145 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34145.desc k)) = true := by decide +kernel
theorem cuts_B18_34273 : (List.range' 34273 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34273.desc k)) = true := by decide +kernel
theorem cuts_B18_34401 : (List.range' 34401 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34401.desc k)) = true := by decide +kernel
theorem cuts_B18_34529 : (List.range' 34529 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34529.desc k)) = true := by decide +kernel
theorem cuts_B18_34657 : (List.range' 34657 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34657.desc k)) = true := by decide +kernel
theorem cuts_B18_34785 : (List.range' 34785 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34785.desc k)) = true := by decide +kernel
theorem cuts_B18_34913 : (List.range' 34913 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_34913.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B18_31969.desc 31969 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32097.desc 32097 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32225.desc 32225 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32353.desc 32353 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32481.desc 32481 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32609.desc 32609 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32737.desc 32737 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32865.desc 32865 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_32993.desc 32993 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_33121.desc 33121 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_33249.desc 33249 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_33377.desc 33377 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_33505.desc 33505 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_33633.desc 33633 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_33761.desc 33761 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_33889.desc 33889 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34017.desc 34017 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34145.desc 34145 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34273.desc 34273 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34401.desc 34401 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34529.desc 34529 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34657.desc 34657 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34785.desc 34785 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_34913.desc 34913 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 31969 35041 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_31969.desc 46291 31969 128 Z3Tree.Checks.B18_31969.chunk_checked hfree) (csem_of_cuts cuts_B18_31969))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32097.desc 46291 32097 128 Z3Tree.Checks.B18_32097.chunk_checked hfree) (csem_of_cuts cuts_B18_32097))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32225.desc 46291 32225 128 Z3Tree.Checks.B18_32225.chunk_checked hfree) (csem_of_cuts cuts_B18_32225))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32353.desc 46291 32353 128 Z3Tree.Checks.B18_32353.chunk_checked hfree) (csem_of_cuts cuts_B18_32353))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32481.desc 46291 32481 128 Z3Tree.Checks.B18_32481.chunk_checked hfree) (csem_of_cuts cuts_B18_32481))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32609.desc 46291 32609 128 Z3Tree.Checks.B18_32609.chunk_checked hfree) (csem_of_cuts cuts_B18_32609))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32737.desc 46291 32737 128 Z3Tree.Checks.B18_32737.chunk_checked hfree) (csem_of_cuts cuts_B18_32737))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32865.desc 46291 32865 128 Z3Tree.Checks.B18_32865.chunk_checked hfree) (csem_of_cuts cuts_B18_32865))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_32993.desc 46291 32993 128 Z3Tree.Checks.B18_32993.chunk_checked hfree) (csem_of_cuts cuts_B18_32993))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_33121.desc 46291 33121 128 Z3Tree.Checks.B18_33121.chunk_checked hfree) (csem_of_cuts cuts_B18_33121))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_33249.desc 46291 33249 128 Z3Tree.Checks.B18_33249.chunk_checked hfree) (csem_of_cuts cuts_B18_33249))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_33377.desc 46291 33377 128 Z3Tree.Checks.B18_33377.chunk_checked hfree) (csem_of_cuts cuts_B18_33377))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_33505.desc 46291 33505 128 Z3Tree.Checks.B18_33505.chunk_checked hfree) (csem_of_cuts cuts_B18_33505))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_33633.desc 46291 33633 128 Z3Tree.Checks.B18_33633.chunk_checked hfree) (csem_of_cuts cuts_B18_33633))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_33761.desc 46291 33761 128 Z3Tree.Checks.B18_33761.chunk_checked hfree) (csem_of_cuts cuts_B18_33761))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_33889.desc 46291 33889 128 Z3Tree.Checks.B18_33889.chunk_checked hfree) (csem_of_cuts cuts_B18_33889))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_34017.desc 46291 34017 128 Z3Tree.Checks.B18_34017.chunk_checked hfree) (csem_of_cuts cuts_B18_34017))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_34145.desc 46291 34145 128 Z3Tree.Checks.B18_34145.chunk_checked hfree) (csem_of_cuts cuts_B18_34145))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_34273.desc 46291 34273 128 Z3Tree.Checks.B18_34273.chunk_checked hfree) (csem_of_cuts cuts_B18_34273))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_34401.desc 46291 34401 128 Z3Tree.Checks.B18_34401.chunk_checked hfree) (csem_of_cuts cuts_B18_34401))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_34529.desc 46291 34529 128 Z3Tree.Checks.B18_34529.chunk_checked hfree) (csem_of_cuts cuts_B18_34529))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_34657.desc 46291 34657 128 Z3Tree.Checks.B18_34657.chunk_checked hfree) (csem_of_cuts cuts_B18_34657))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_34785.desc 46291 34785 128 Z3Tree.Checks.B18_34785.chunk_checked hfree) (csem_of_cuts cuts_B18_34785))
    (bsem_mk (psem_of_all Z3Tree.Checks.B18_34913.desc 46291 34913 128 Z3Tree.Checks.B18_34913.chunk_checked hfree) (csem_of_cuts cuts_B18_34913))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB19_1
