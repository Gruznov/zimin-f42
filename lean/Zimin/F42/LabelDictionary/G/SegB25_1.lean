import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B24_73159
import Zimin.F42.Z3Tree.Checks.B24_73191
import Zimin.F42.Z3Tree.Checks.B24_73223
import Zimin.F42.Z3Tree.Checks.B24_73255
import Zimin.F42.Z3Tree.Checks.B24_73287
import Zimin.F42.Z3Tree.Checks.B24_73319
import Zimin.F42.Z3Tree.Checks.B24_73351
import Zimin.F42.Z3Tree.Checks.B24_73383
import Zimin.F42.Z3Tree.Checks.B24_73415
import Zimin.F42.Z3Tree.Checks.B24_73447
import Zimin.F42.Z3Tree.Checks.B24_73479
import Zimin.F42.Z3Tree.Checks.B24_73511
import Zimin.F42.Z3Tree.Checks.B24_73543
import Zimin.F42.Z3Tree.Checks.B24_73575
import Zimin.F42.Z3Tree.Checks.B24_73607
import Zimin.F42.Z3Tree.Checks.B24_73639
import Zimin.F42.Z3Tree.Checks.B24_73671
import Zimin.F42.Z3Tree.Checks.B24_73703
import Zimin.F42.Z3Tree.Checks.B24_73735
import Zimin.F42.Z3Tree.Checks.B24_73767
import Zimin.F42.Z3Tree.Checks.B24_73799
import Zimin.F42.Z3Tree.Checks.B24_73831
import Zimin.F42.Z3Tree.Checks.B24_73863
import Zimin.F42.Z3Tree.Checks.B24_73895

/-!
# Boundary and dictionary — G.SegB25_1: the check (C) and the pairs of the group SegB25_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 73159 … 73926, 1136 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB25_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B24_73159 : (List.range' 73159 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73159.desc k)) = true := by decide +kernel
theorem cuts_B24_73191 : (List.range' 73191 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73191.desc k)) = true := by decide +kernel
theorem cuts_B24_73223 : (List.range' 73223 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73223.desc k)) = true := by decide +kernel
theorem cuts_B24_73255 : (List.range' 73255 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73255.desc k)) = true := by decide +kernel
theorem cuts_B24_73287 : (List.range' 73287 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73287.desc k)) = true := by decide +kernel
theorem cuts_B24_73319 : (List.range' 73319 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73319.desc k)) = true := by decide +kernel
theorem cuts_B24_73351 : (List.range' 73351 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73351.desc k)) = true := by decide +kernel
theorem cuts_B24_73383 : (List.range' 73383 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73383.desc k)) = true := by decide +kernel
theorem cuts_B24_73415 : (List.range' 73415 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73415.desc k)) = true := by decide +kernel
theorem cuts_B24_73447 : (List.range' 73447 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73447.desc k)) = true := by decide +kernel
theorem cuts_B24_73479 : (List.range' 73479 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73479.desc k)) = true := by decide +kernel
theorem cuts_B24_73511 : (List.range' 73511 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73511.desc k)) = true := by decide +kernel
theorem cuts_B24_73543 : (List.range' 73543 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73543.desc k)) = true := by decide +kernel
theorem cuts_B24_73575 : (List.range' 73575 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73575.desc k)) = true := by decide +kernel
theorem cuts_B24_73607 : (List.range' 73607 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73607.desc k)) = true := by decide +kernel
theorem cuts_B24_73639 : (List.range' 73639 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73639.desc k)) = true := by decide +kernel
theorem cuts_B24_73671 : (List.range' 73671 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73671.desc k)) = true := by decide +kernel
theorem cuts_B24_73703 : (List.range' 73703 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73703.desc k)) = true := by decide +kernel
theorem cuts_B24_73735 : (List.range' 73735 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73735.desc k)) = true := by decide +kernel
theorem cuts_B24_73767 : (List.range' 73767 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73767.desc k)) = true := by decide +kernel
theorem cuts_B24_73799 : (List.range' 73799 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73799.desc k)) = true := by decide +kernel
theorem cuts_B24_73831 : (List.range' 73831 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73831.desc k)) = true := by decide +kernel
theorem cuts_B24_73863 : (List.range' 73863 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73863.desc k)) = true := by decide +kernel
theorem cuts_B24_73895 : (List.range' 73895 32).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B24_73895.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B24_73159.desc 73159 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73191.desc 73191 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73223.desc 73223 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73255.desc 73255 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73287.desc 73287 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73319.desc 73319 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73351.desc 73351 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73383.desc 73383 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73415.desc 73415 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73447.desc 73447 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73479.desc 73479 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73511.desc 73511 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73543.desc 73543 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73575.desc 73575 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73607.desc 73607 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73639.desc 73639 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73671.desc 73671 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73703.desc 73703 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73735.desc 73735 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73767.desc 73767 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73799.desc 73799 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73831.desc 73831 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73863.desc 73863 32 ++ (entriesOf wordAt3 Z3Tree.Checks.B24_73895.desc 73895 32)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 73159 73927 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73159.desc 76469 73159 32 Z3Tree.Checks.B24_73159.chunk_checked hfree) (csem_of_cuts cuts_B24_73159))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73191.desc 76469 73191 32 Z3Tree.Checks.B24_73191.chunk_checked hfree) (csem_of_cuts cuts_B24_73191))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73223.desc 76469 73223 32 Z3Tree.Checks.B24_73223.chunk_checked hfree) (csem_of_cuts cuts_B24_73223))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73255.desc 76469 73255 32 Z3Tree.Checks.B24_73255.chunk_checked hfree) (csem_of_cuts cuts_B24_73255))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73287.desc 76469 73287 32 Z3Tree.Checks.B24_73287.chunk_checked hfree) (csem_of_cuts cuts_B24_73287))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73319.desc 76469 73319 32 Z3Tree.Checks.B24_73319.chunk_checked hfree) (csem_of_cuts cuts_B24_73319))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73351.desc 76469 73351 32 Z3Tree.Checks.B24_73351.chunk_checked hfree) (csem_of_cuts cuts_B24_73351))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73383.desc 76469 73383 32 Z3Tree.Checks.B24_73383.chunk_checked hfree) (csem_of_cuts cuts_B24_73383))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73415.desc 76469 73415 32 Z3Tree.Checks.B24_73415.chunk_checked hfree) (csem_of_cuts cuts_B24_73415))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73447.desc 76469 73447 32 Z3Tree.Checks.B24_73447.chunk_checked hfree) (csem_of_cuts cuts_B24_73447))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73479.desc 76469 73479 32 Z3Tree.Checks.B24_73479.chunk_checked hfree) (csem_of_cuts cuts_B24_73479))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73511.desc 76469 73511 32 Z3Tree.Checks.B24_73511.chunk_checked hfree) (csem_of_cuts cuts_B24_73511))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73543.desc 76469 73543 32 Z3Tree.Checks.B24_73543.chunk_checked hfree) (csem_of_cuts cuts_B24_73543))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73575.desc 76469 73575 32 Z3Tree.Checks.B24_73575.chunk_checked hfree) (csem_of_cuts cuts_B24_73575))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73607.desc 76469 73607 32 Z3Tree.Checks.B24_73607.chunk_checked hfree) (csem_of_cuts cuts_B24_73607))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73639.desc 76469 73639 32 Z3Tree.Checks.B24_73639.chunk_checked hfree) (csem_of_cuts cuts_B24_73639))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73671.desc 76469 73671 32 Z3Tree.Checks.B24_73671.chunk_checked hfree) (csem_of_cuts cuts_B24_73671))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73703.desc 76469 73703 32 Z3Tree.Checks.B24_73703.chunk_checked hfree) (csem_of_cuts cuts_B24_73703))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73735.desc 76469 73735 32 Z3Tree.Checks.B24_73735.chunk_checked hfree) (csem_of_cuts cuts_B24_73735))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73767.desc 76469 73767 32 Z3Tree.Checks.B24_73767.chunk_checked hfree) (csem_of_cuts cuts_B24_73767))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73799.desc 76469 73799 32 Z3Tree.Checks.B24_73799.chunk_checked hfree) (csem_of_cuts cuts_B24_73799))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73831.desc 76469 73831 32 Z3Tree.Checks.B24_73831.chunk_checked hfree) (csem_of_cuts cuts_B24_73831))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B24_73863.desc 76469 73863 32 Z3Tree.Checks.B24_73863.chunk_checked hfree) (csem_of_cuts cuts_B24_73863))
    (bsem_mk (psem_of_all Z3Tree.Checks.B24_73895.desc 76469 73895 32 Z3Tree.Checks.B24_73895.chunk_checked hfree) (csem_of_cuts cuts_B24_73895))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB25_1
