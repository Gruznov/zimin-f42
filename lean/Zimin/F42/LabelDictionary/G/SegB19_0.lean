import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B18_28897
import Zimin.F42.Z3Tree.Checks.B18_29025
import Zimin.F42.Z3Tree.Checks.B18_29153
import Zimin.F42.Z3Tree.Checks.B18_29281
import Zimin.F42.Z3Tree.Checks.B18_29409
import Zimin.F42.Z3Tree.Checks.B18_29537
import Zimin.F42.Z3Tree.Checks.B18_29665
import Zimin.F42.Z3Tree.Checks.B18_29793
import Zimin.F42.Z3Tree.Checks.B18_29921
import Zimin.F42.Z3Tree.Checks.B18_30049
import Zimin.F42.Z3Tree.Checks.B18_30177
import Zimin.F42.Z3Tree.Checks.B18_30305
import Zimin.F42.Z3Tree.Checks.B18_30433
import Zimin.F42.Z3Tree.Checks.B18_30561
import Zimin.F42.Z3Tree.Checks.B18_30689
import Zimin.F42.Z3Tree.Checks.B18_30817
import Zimin.F42.Z3Tree.Checks.B18_30945
import Zimin.F42.Z3Tree.Checks.B18_31073
import Zimin.F42.Z3Tree.Checks.B18_31201
import Zimin.F42.Z3Tree.Checks.B18_31329
import Zimin.F42.Z3Tree.Checks.B18_31457
import Zimin.F42.Z3Tree.Checks.B18_31585
import Zimin.F42.Z3Tree.Checks.B18_31713
import Zimin.F42.Z3Tree.Checks.B18_31841

/-!
# Boundary and dictionary — G.SegB19_0: the check (C) and the pairs of the group SegB19_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 28897 … 31968, 2920 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB19_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B18_28897 : (List.range' 28897 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_28897.desc k)) = true := by decide +kernel
theorem cuts_B18_29025 : (List.range' 29025 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29025.desc k)) = true := by decide +kernel
theorem cuts_B18_29153 : (List.range' 29153 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29153.desc k)) = true := by decide +kernel
theorem cuts_B18_29281 : (List.range' 29281 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29281.desc k)) = true := by decide +kernel
theorem cuts_B18_29409 : (List.range' 29409 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29409.desc k)) = true := by decide +kernel
theorem cuts_B18_29537 : (List.range' 29537 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29537.desc k)) = true := by decide +kernel
theorem cuts_B18_29665 : (List.range' 29665 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29665.desc k)) = true := by decide +kernel
theorem cuts_B18_29793 : (List.range' 29793 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29793.desc k)) = true := by decide +kernel
theorem cuts_B18_29921 : (List.range' 29921 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_29921.desc k)) = true := by decide +kernel
theorem cuts_B18_30049 : (List.range' 30049 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30049.desc k)) = true := by decide +kernel
theorem cuts_B18_30177 : (List.range' 30177 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30177.desc k)) = true := by decide +kernel
theorem cuts_B18_30305 : (List.range' 30305 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30305.desc k)) = true := by decide +kernel
theorem cuts_B18_30433 : (List.range' 30433 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30433.desc k)) = true := by decide +kernel
theorem cuts_B18_30561 : (List.range' 30561 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30561.desc k)) = true := by decide +kernel
theorem cuts_B18_30689 : (List.range' 30689 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30689.desc k)) = true := by decide +kernel
theorem cuts_B18_30817 : (List.range' 30817 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30817.desc k)) = true := by decide +kernel
theorem cuts_B18_30945 : (List.range' 30945 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_30945.desc k)) = true := by decide +kernel
theorem cuts_B18_31073 : (List.range' 31073 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31073.desc k)) = true := by decide +kernel
theorem cuts_B18_31201 : (List.range' 31201 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31201.desc k)) = true := by decide +kernel
theorem cuts_B18_31329 : (List.range' 31329 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31329.desc k)) = true := by decide +kernel
theorem cuts_B18_31457 : (List.range' 31457 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31457.desc k)) = true := by decide +kernel
theorem cuts_B18_31585 : (List.range' 31585 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31585.desc k)) = true := by decide +kernel
theorem cuts_B18_31713 : (List.range' 31713 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31713.desc k)) = true := by decide +kernel
theorem cuts_B18_31841 : (List.range' 31841 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B18_31841.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B18_28897.desc 28897 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29025.desc 29025 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29153.desc 29153 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29281.desc 29281 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29409.desc 29409 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29537.desc 29537 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29665.desc 29665 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29793.desc 29793 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_29921.desc 29921 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30049.desc 30049 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30177.desc 30177 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30305.desc 30305 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30433.desc 30433 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30561.desc 30561 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30689.desc 30689 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30817.desc 30817 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_30945.desc 30945 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_31073.desc 31073 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_31201.desc 31201 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_31329.desc 31329 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_31457.desc 31457 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_31585.desc 31585 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_31713.desc 31713 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B18_31841.desc 31841 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 28897 31969 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_28897.desc 46291 28897 128 Z3Tree.Checks.B18_28897.chunk_checked hfree) (csem_of_cuts cuts_B18_28897))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29025.desc 46291 29025 128 Z3Tree.Checks.B18_29025.chunk_checked hfree) (csem_of_cuts cuts_B18_29025))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29153.desc 46291 29153 128 Z3Tree.Checks.B18_29153.chunk_checked hfree) (csem_of_cuts cuts_B18_29153))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29281.desc 46291 29281 128 Z3Tree.Checks.B18_29281.chunk_checked hfree) (csem_of_cuts cuts_B18_29281))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29409.desc 46291 29409 128 Z3Tree.Checks.B18_29409.chunk_checked hfree) (csem_of_cuts cuts_B18_29409))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29537.desc 46291 29537 128 Z3Tree.Checks.B18_29537.chunk_checked hfree) (csem_of_cuts cuts_B18_29537))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29665.desc 46291 29665 128 Z3Tree.Checks.B18_29665.chunk_checked hfree) (csem_of_cuts cuts_B18_29665))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29793.desc 46291 29793 128 Z3Tree.Checks.B18_29793.chunk_checked hfree) (csem_of_cuts cuts_B18_29793))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_29921.desc 46291 29921 128 Z3Tree.Checks.B18_29921.chunk_checked hfree) (csem_of_cuts cuts_B18_29921))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30049.desc 46291 30049 128 Z3Tree.Checks.B18_30049.chunk_checked hfree) (csem_of_cuts cuts_B18_30049))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30177.desc 46291 30177 128 Z3Tree.Checks.B18_30177.chunk_checked hfree) (csem_of_cuts cuts_B18_30177))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30305.desc 46291 30305 128 Z3Tree.Checks.B18_30305.chunk_checked hfree) (csem_of_cuts cuts_B18_30305))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30433.desc 46291 30433 128 Z3Tree.Checks.B18_30433.chunk_checked hfree) (csem_of_cuts cuts_B18_30433))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30561.desc 46291 30561 128 Z3Tree.Checks.B18_30561.chunk_checked hfree) (csem_of_cuts cuts_B18_30561))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30689.desc 46291 30689 128 Z3Tree.Checks.B18_30689.chunk_checked hfree) (csem_of_cuts cuts_B18_30689))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30817.desc 46291 30817 128 Z3Tree.Checks.B18_30817.chunk_checked hfree) (csem_of_cuts cuts_B18_30817))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_30945.desc 46291 30945 128 Z3Tree.Checks.B18_30945.chunk_checked hfree) (csem_of_cuts cuts_B18_30945))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_31073.desc 46291 31073 128 Z3Tree.Checks.B18_31073.chunk_checked hfree) (csem_of_cuts cuts_B18_31073))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_31201.desc 46291 31201 128 Z3Tree.Checks.B18_31201.chunk_checked hfree) (csem_of_cuts cuts_B18_31201))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_31329.desc 46291 31329 128 Z3Tree.Checks.B18_31329.chunk_checked hfree) (csem_of_cuts cuts_B18_31329))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_31457.desc 46291 31457 128 Z3Tree.Checks.B18_31457.chunk_checked hfree) (csem_of_cuts cuts_B18_31457))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_31585.desc 46291 31585 128 Z3Tree.Checks.B18_31585.chunk_checked hfree) (csem_of_cuts cuts_B18_31585))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B18_31713.desc 46291 31713 128 Z3Tree.Checks.B18_31713.chunk_checked hfree) (csem_of_cuts cuts_B18_31713))
    (bsem_mk (psem_of_all Z3Tree.Checks.B18_31841.desc 46291 31841 128 Z3Tree.Checks.B18_31841.chunk_checked hfree) (csem_of_cuts cuts_B18_31841))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB19_0
