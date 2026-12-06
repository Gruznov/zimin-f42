import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B21_56347
import Zimin.F42.Z3Tree.Checks.B21_56411
import Zimin.F42.Z3Tree.Checks.B21_56475
import Zimin.F42.Z3Tree.Checks.B21_56539
import Zimin.F42.Z3Tree.Checks.B21_56603
import Zimin.F42.Z3Tree.Checks.B21_56667
import Zimin.F42.Z3Tree.Checks.B21_56731
import Zimin.F42.Z3Tree.Checks.B21_56795
import Zimin.F42.Z3Tree.Checks.B21_56859
import Zimin.F42.Z3Tree.Checks.B21_56923
import Zimin.F42.Z3Tree.Checks.B21_56987
import Zimin.F42.Z3Tree.Checks.B21_57051
import Zimin.F42.Z3Tree.Checks.B21_57115
import Zimin.F42.Z3Tree.Checks.B21_57179
import Zimin.F42.Z3Tree.Checks.B21_57243
import Zimin.F42.Z3Tree.Checks.B21_57307
import Zimin.F42.Z3Tree.Checks.B21_57371
import Zimin.F42.Z3Tree.Checks.B21_57435
import Zimin.F42.Z3Tree.Checks.B21_57499
import Zimin.F42.Z3Tree.Checks.B21_57563
import Zimin.F42.Z3Tree.Checks.B21_57627
import Zimin.F42.Z3Tree.Checks.B21_57691
import Zimin.F42.Z3Tree.Checks.B21_57755
import Zimin.F42.Z3Tree.Checks.B21_57819

/-!
# Boundary and dictionary — G.SegB22_1: the check (C) and the pairs of the group SegB22_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 56347 … 57882, 1853 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB22_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B21_56347 : (List.range' 56347 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56347.desc k)) = true := by decide +kernel
theorem cuts_B21_56411 : (List.range' 56411 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56411.desc k)) = true := by decide +kernel
theorem cuts_B21_56475 : (List.range' 56475 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56475.desc k)) = true := by decide +kernel
theorem cuts_B21_56539 : (List.range' 56539 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56539.desc k)) = true := by decide +kernel
theorem cuts_B21_56603 : (List.range' 56603 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56603.desc k)) = true := by decide +kernel
theorem cuts_B21_56667 : (List.range' 56667 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56667.desc k)) = true := by decide +kernel
theorem cuts_B21_56731 : (List.range' 56731 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56731.desc k)) = true := by decide +kernel
theorem cuts_B21_56795 : (List.range' 56795 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56795.desc k)) = true := by decide +kernel
theorem cuts_B21_56859 : (List.range' 56859 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56859.desc k)) = true := by decide +kernel
theorem cuts_B21_56923 : (List.range' 56923 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56923.desc k)) = true := by decide +kernel
theorem cuts_B21_56987 : (List.range' 56987 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_56987.desc k)) = true := by decide +kernel
theorem cuts_B21_57051 : (List.range' 57051 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57051.desc k)) = true := by decide +kernel
theorem cuts_B21_57115 : (List.range' 57115 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57115.desc k)) = true := by decide +kernel
theorem cuts_B21_57179 : (List.range' 57179 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57179.desc k)) = true := by decide +kernel
theorem cuts_B21_57243 : (List.range' 57243 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57243.desc k)) = true := by decide +kernel
theorem cuts_B21_57307 : (List.range' 57307 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57307.desc k)) = true := by decide +kernel
theorem cuts_B21_57371 : (List.range' 57371 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57371.desc k)) = true := by decide +kernel
theorem cuts_B21_57435 : (List.range' 57435 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57435.desc k)) = true := by decide +kernel
theorem cuts_B21_57499 : (List.range' 57499 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57499.desc k)) = true := by decide +kernel
theorem cuts_B21_57563 : (List.range' 57563 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57563.desc k)) = true := by decide +kernel
theorem cuts_B21_57627 : (List.range' 57627 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57627.desc k)) = true := by decide +kernel
theorem cuts_B21_57691 : (List.range' 57691 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57691.desc k)) = true := by decide +kernel
theorem cuts_B21_57755 : (List.range' 57755 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57755.desc k)) = true := by decide +kernel
theorem cuts_B21_57819 : (List.range' 57819 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B21_57819.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B21_56347.desc 56347 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56411.desc 56411 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56475.desc 56475 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56539.desc 56539 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56603.desc 56603 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56667.desc 56667 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56731.desc 56731 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56795.desc 56795 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56859.desc 56859 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56923.desc 56923 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_56987.desc 56987 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57051.desc 57051 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57115.desc 57115 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57179.desc 57179 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57243.desc 57243 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57307.desc 57307 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57371.desc 57371 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57435.desc 57435 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57499.desc 57499 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57563.desc 57563 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57627.desc 57627 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57691.desc 57691 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57755.desc 57755 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B21_57819.desc 57819 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 56347 57883 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56347.desc 68187 56347 64 Z3Tree.Checks.B21_56347.chunk_checked hfree) (csem_of_cuts cuts_B21_56347))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56411.desc 68187 56411 64 Z3Tree.Checks.B21_56411.chunk_checked hfree) (csem_of_cuts cuts_B21_56411))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56475.desc 68187 56475 64 Z3Tree.Checks.B21_56475.chunk_checked hfree) (csem_of_cuts cuts_B21_56475))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56539.desc 68187 56539 64 Z3Tree.Checks.B21_56539.chunk_checked hfree) (csem_of_cuts cuts_B21_56539))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56603.desc 68187 56603 64 Z3Tree.Checks.B21_56603.chunk_checked hfree) (csem_of_cuts cuts_B21_56603))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56667.desc 68187 56667 64 Z3Tree.Checks.B21_56667.chunk_checked hfree) (csem_of_cuts cuts_B21_56667))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56731.desc 68187 56731 64 Z3Tree.Checks.B21_56731.chunk_checked hfree) (csem_of_cuts cuts_B21_56731))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56795.desc 68187 56795 64 Z3Tree.Checks.B21_56795.chunk_checked hfree) (csem_of_cuts cuts_B21_56795))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56859.desc 68187 56859 64 Z3Tree.Checks.B21_56859.chunk_checked hfree) (csem_of_cuts cuts_B21_56859))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56923.desc 68187 56923 64 Z3Tree.Checks.B21_56923.chunk_checked hfree) (csem_of_cuts cuts_B21_56923))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_56987.desc 68187 56987 64 Z3Tree.Checks.B21_56987.chunk_checked hfree) (csem_of_cuts cuts_B21_56987))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57051.desc 68187 57051 64 Z3Tree.Checks.B21_57051.chunk_checked hfree) (csem_of_cuts cuts_B21_57051))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57115.desc 68187 57115 64 Z3Tree.Checks.B21_57115.chunk_checked hfree) (csem_of_cuts cuts_B21_57115))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57179.desc 68187 57179 64 Z3Tree.Checks.B21_57179.chunk_checked hfree) (csem_of_cuts cuts_B21_57179))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57243.desc 68187 57243 64 Z3Tree.Checks.B21_57243.chunk_checked hfree) (csem_of_cuts cuts_B21_57243))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57307.desc 68187 57307 64 Z3Tree.Checks.B21_57307.chunk_checked hfree) (csem_of_cuts cuts_B21_57307))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57371.desc 68187 57371 64 Z3Tree.Checks.B21_57371.chunk_checked hfree) (csem_of_cuts cuts_B21_57371))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57435.desc 68187 57435 64 Z3Tree.Checks.B21_57435.chunk_checked hfree) (csem_of_cuts cuts_B21_57435))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57499.desc 68187 57499 64 Z3Tree.Checks.B21_57499.chunk_checked hfree) (csem_of_cuts cuts_B21_57499))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57563.desc 68187 57563 64 Z3Tree.Checks.B21_57563.chunk_checked hfree) (csem_of_cuts cuts_B21_57563))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57627.desc 68187 57627 64 Z3Tree.Checks.B21_57627.chunk_checked hfree) (csem_of_cuts cuts_B21_57627))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57691.desc 68187 57691 64 Z3Tree.Checks.B21_57691.chunk_checked hfree) (csem_of_cuts cuts_B21_57691))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B21_57755.desc 68187 57755 64 Z3Tree.Checks.B21_57755.chunk_checked hfree) (csem_of_cuts cuts_B21_57755))
    (bsem_mk (psem_of_all Z3Tree.Checks.B21_57819.desc 68187 57819 64 Z3Tree.Checks.B21_57819.chunk_checked hfree) (csem_of_cuts cuts_B21_57819))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB22_1
