import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B24_72391
import Zimin.F42.Z3Tree.Checks.B24_72423
import Zimin.F42.Z3Tree.Checks.B24_72455
import Zimin.F42.Z3Tree.Checks.B24_72487
import Zimin.F42.Z3Tree.Checks.B24_72519
import Zimin.F42.Z3Tree.Checks.B24_72551
import Zimin.F42.Z3Tree.Checks.B24_72583
import Zimin.F42.Z3Tree.Checks.B24_72615
import Zimin.F42.Z3Tree.Checks.B24_72647
import Zimin.F42.Z3Tree.Checks.B24_72679
import Zimin.F42.Z3Tree.Checks.B24_72711
import Zimin.F42.Z3Tree.Checks.B24_72743
import Zimin.F42.Z3Tree.Checks.B24_72775
import Zimin.F42.Z3Tree.Checks.B24_72807
import Zimin.F42.Z3Tree.Checks.B24_72839
import Zimin.F42.Z3Tree.Checks.B24_72871
import Zimin.F42.Z3Tree.Checks.B24_72903
import Zimin.F42.Z3Tree.Checks.B24_72935
import Zimin.F42.Z3Tree.Checks.B24_72967
import Zimin.F42.Z3Tree.Checks.B24_72999
import Zimin.F42.Z3Tree.Checks.B24_73031
import Zimin.F42.Z3Tree.Checks.B24_73063
import Zimin.F42.Z3Tree.Checks.B24_73095
import Zimin.F42.Z3Tree.Checks.B24_73127

/-!
# Boundary and dictionary — G.SegB25_0: the check (C) and the pairs of the group SegB25_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 72391 … 73158, 1111 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB25_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B24_72391 : (List.range' 72391 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72391.desc k)) = true := by decide +kernel
theorem cuts_B24_72423 : (List.range' 72423 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72423.desc k)) = true := by decide +kernel
theorem cuts_B24_72455 : (List.range' 72455 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72455.desc k)) = true := by decide +kernel
theorem cuts_B24_72487 : (List.range' 72487 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72487.desc k)) = true := by decide +kernel
theorem cuts_B24_72519 : (List.range' 72519 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72519.desc k)) = true := by decide +kernel
theorem cuts_B24_72551 : (List.range' 72551 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72551.desc k)) = true := by decide +kernel
theorem cuts_B24_72583 : (List.range' 72583 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72583.desc k)) = true := by decide +kernel
theorem cuts_B24_72615 : (List.range' 72615 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72615.desc k)) = true := by decide +kernel
theorem cuts_B24_72647 : (List.range' 72647 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72647.desc k)) = true := by decide +kernel
theorem cuts_B24_72679 : (List.range' 72679 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72679.desc k)) = true := by decide +kernel
theorem cuts_B24_72711 : (List.range' 72711 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72711.desc k)) = true := by decide +kernel
theorem cuts_B24_72743 : (List.range' 72743 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72743.desc k)) = true := by decide +kernel
theorem cuts_B24_72775 : (List.range' 72775 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72775.desc k)) = true := by decide +kernel
theorem cuts_B24_72807 : (List.range' 72807 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72807.desc k)) = true := by decide +kernel
theorem cuts_B24_72839 : (List.range' 72839 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72839.desc k)) = true := by decide +kernel
theorem cuts_B24_72871 : (List.range' 72871 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72871.desc k)) = true := by decide +kernel
theorem cuts_B24_72903 : (List.range' 72903 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72903.desc k)) = true := by decide +kernel
theorem cuts_B24_72935 : (List.range' 72935 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72935.desc k)) = true := by decide +kernel
theorem cuts_B24_72967 : (List.range' 72967 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72967.desc k)) = true := by decide +kernel
theorem cuts_B24_72999 : (List.range' 72999 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_72999.desc k)) = true := by decide +kernel
theorem cuts_B24_73031 : (List.range' 73031 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73031.desc k)) = true := by decide +kernel
theorem cuts_B24_73063 : (List.range' 73063 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73063.desc k)) = true := by decide +kernel
theorem cuts_B24_73095 : (List.range' 73095 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73095.desc k)) = true := by decide +kernel
theorem cuts_B24_73127 : (List.range' 73127 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73127.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B24_72391.desc 72391 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72423.desc 72423 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72455.desc 72455 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72487.desc 72487 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72519.desc 72519 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72551.desc 72551 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72583.desc 72583 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72615.desc 72615 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72647.desc 72647 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72679.desc 72679 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72711.desc 72711 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72743.desc 72743 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72775.desc 72775 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72807.desc 72807 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72839.desc 72839 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72871.desc 72871 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72903.desc 72903 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72935.desc 72935 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72967.desc 72967 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_72999.desc 72999 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73031.desc 73031 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73063.desc 73063 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73095.desc 73095 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73127.desc 73127 32)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 72391 73159 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72391.desc 76469 72391 32 Z3Tree.Checks.B24_72391.chunk_checked hfree) (csem_of_cuts cuts_B24_72391))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72423.desc 76469 72423 32 Z3Tree.Checks.B24_72423.chunk_checked hfree) (csem_of_cuts cuts_B24_72423))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72455.desc 76469 72455 32 Z3Tree.Checks.B24_72455.chunk_checked hfree) (csem_of_cuts cuts_B24_72455))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72487.desc 76469 72487 32 Z3Tree.Checks.B24_72487.chunk_checked hfree) (csem_of_cuts cuts_B24_72487))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72519.desc 76469 72519 32 Z3Tree.Checks.B24_72519.chunk_checked hfree) (csem_of_cuts cuts_B24_72519))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72551.desc 76469 72551 32 Z3Tree.Checks.B24_72551.chunk_checked hfree) (csem_of_cuts cuts_B24_72551))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72583.desc 76469 72583 32 Z3Tree.Checks.B24_72583.chunk_checked hfree) (csem_of_cuts cuts_B24_72583))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72615.desc 76469 72615 32 Z3Tree.Checks.B24_72615.chunk_checked hfree) (csem_of_cuts cuts_B24_72615))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72647.desc 76469 72647 32 Z3Tree.Checks.B24_72647.chunk_checked hfree) (csem_of_cuts cuts_B24_72647))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72679.desc 76469 72679 32 Z3Tree.Checks.B24_72679.chunk_checked hfree) (csem_of_cuts cuts_B24_72679))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72711.desc 76469 72711 32 Z3Tree.Checks.B24_72711.chunk_checked hfree) (csem_of_cuts cuts_B24_72711))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72743.desc 76469 72743 32 Z3Tree.Checks.B24_72743.chunk_checked hfree) (csem_of_cuts cuts_B24_72743))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72775.desc 76469 72775 32 Z3Tree.Checks.B24_72775.chunk_checked hfree) (csem_of_cuts cuts_B24_72775))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72807.desc 76469 72807 32 Z3Tree.Checks.B24_72807.chunk_checked hfree) (csem_of_cuts cuts_B24_72807))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72839.desc 76469 72839 32 Z3Tree.Checks.B24_72839.chunk_checked hfree) (csem_of_cuts cuts_B24_72839))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72871.desc 76469 72871 32 Z3Tree.Checks.B24_72871.chunk_checked hfree) (csem_of_cuts cuts_B24_72871))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72903.desc 76469 72903 32 Z3Tree.Checks.B24_72903.chunk_checked hfree) (csem_of_cuts cuts_B24_72903))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72935.desc 76469 72935 32 Z3Tree.Checks.B24_72935.chunk_checked hfree) (csem_of_cuts cuts_B24_72935))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72967.desc 76469 72967 32 Z3Tree.Checks.B24_72967.chunk_checked hfree) (csem_of_cuts cuts_B24_72967))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_72999.desc 76469 72999 32 Z3Tree.Checks.B24_72999.chunk_checked hfree) (csem_of_cuts cuts_B24_72999))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73031.desc 76469 73031 32 Z3Tree.Checks.B24_73031.chunk_checked hfree) (csem_of_cuts cuts_B24_73031))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73063.desc 76469 73063 32 Z3Tree.Checks.B24_73063.chunk_checked hfree) (csem_of_cuts cuts_B24_73063))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73095.desc 76469 73095 32 Z3Tree.Checks.B24_73095.chunk_checked hfree) (csem_of_cuts cuts_B24_73095))
    (bsem_mk (psem_of_all Z3Tree.Checks.B24_73127.desc 76469 73127 32 Z3Tree.Checks.B24_73127.chunk_checked hfree) (csem_of_cuts cuts_B24_73127))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB25_0
