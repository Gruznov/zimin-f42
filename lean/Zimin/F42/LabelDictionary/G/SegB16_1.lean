import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B15_13463
import Zimin.F42.Z3Tree.Checks.B15_13591
import Zimin.F42.Z3Tree.Checks.B15_13719
import Zimin.F42.Z3Tree.Checks.B15_13847
import Zimin.F42.Z3Tree.Checks.B15_13975
import Zimin.F42.Z3Tree.Checks.B15_14103
import Zimin.F42.Z3Tree.Checks.B15_14231
import Zimin.F42.Z3Tree.Checks.B15_14359
import Zimin.F42.Z3Tree.Checks.B15_14487
import Zimin.F42.Z3Tree.Checks.B15_14615
import Zimin.F42.Z3Tree.Checks.B15_14743
import Zimin.F42.Z3Tree.Checks.B15_14871
import Zimin.F42.Z3Tree.Checks.B15_14999

/-!
# Boundary and dictionary — G.SegB16_1: the check (C) and the pairs of the group SegB16_1

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 13
pieces, IDs 13463 … 15114, 1179 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB16_1
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B15_13463 : (List.range' 13463 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13463.desc k)) = true := by decide +kernel
theorem cuts_B15_13591 : (List.range' 13591 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13591.desc k)) = true := by decide +kernel
theorem cuts_B15_13719 : (List.range' 13719 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13719.desc k)) = true := by decide +kernel
theorem cuts_B15_13847 : (List.range' 13847 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13847.desc k)) = true := by decide +kernel
theorem cuts_B15_13975 : (List.range' 13975 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_13975.desc k)) = true := by decide +kernel
theorem cuts_B15_14103 : (List.range' 14103 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14103.desc k)) = true := by decide +kernel
theorem cuts_B15_14231 : (List.range' 14231 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14231.desc k)) = true := by decide +kernel
theorem cuts_B15_14359 : (List.range' 14359 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14359.desc k)) = true := by decide +kernel
theorem cuts_B15_14487 : (List.range' 14487 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14487.desc k)) = true := by decide +kernel
theorem cuts_B15_14615 : (List.range' 14615 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14615.desc k)) = true := by decide +kernel
theorem cuts_B15_14743 : (List.range' 14743 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14743.desc k)) = true := by decide +kernel
theorem cuts_B15_14871 : (List.range' 14871 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14871.desc k)) = true := by decide +kernel
theorem cuts_B15_14999 : (List.range' 14999 116).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B15_14999.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B15_13463.desc 13463 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_13591.desc 13591 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_13719.desc 13719 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_13847.desc 13847 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_13975.desc 13975 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14103.desc 14103 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14231.desc 14231 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14359.desc 14359 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14487.desc 14487 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14615.desc 14615 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14743.desc 14743 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14871.desc 14871 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B15_14999.desc 14999 116))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 13463 15115 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_13463.desc 21353 13463 128 Z3Tree.Checks.B15_13463.chunk_checked hfree) (csem_of_cuts cuts_B15_13463))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_13591.desc 21353 13591 128 Z3Tree.Checks.B15_13591.chunk_checked hfree) (csem_of_cuts cuts_B15_13591))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_13719.desc 21353 13719 128 Z3Tree.Checks.B15_13719.chunk_checked hfree) (csem_of_cuts cuts_B15_13719))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_13847.desc 21353 13847 128 Z3Tree.Checks.B15_13847.chunk_checked hfree) (csem_of_cuts cuts_B15_13847))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_13975.desc 21353 13975 128 Z3Tree.Checks.B15_13975.chunk_checked hfree) (csem_of_cuts cuts_B15_13975))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_14103.desc 21353 14103 128 Z3Tree.Checks.B15_14103.chunk_checked hfree) (csem_of_cuts cuts_B15_14103))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_14231.desc 21353 14231 128 Z3Tree.Checks.B15_14231.chunk_checked hfree) (csem_of_cuts cuts_B15_14231))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_14359.desc 21353 14359 128 Z3Tree.Checks.B15_14359.chunk_checked hfree) (csem_of_cuts cuts_B15_14359))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_14487.desc 21353 14487 128 Z3Tree.Checks.B15_14487.chunk_checked hfree) (csem_of_cuts cuts_B15_14487))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_14615.desc 21353 14615 128 Z3Tree.Checks.B15_14615.chunk_checked hfree) (csem_of_cuts cuts_B15_14615))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_14743.desc 21353 14743 128 Z3Tree.Checks.B15_14743.chunk_checked hfree) (csem_of_cuts cuts_B15_14743))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B15_14871.desc 21353 14871 128 Z3Tree.Checks.B15_14871.chunk_checked hfree) (csem_of_cuts cuts_B15_14871))
    (bsem_mk (psem_of_all Z3Tree.Checks.B15_14999.desc 21353 14999 116 Z3Tree.Checks.B15_14999.chunk_checked hfree) (csem_of_cuts cuts_B15_14999)))))))))))))
end Zimin.F42.LabelDictionary.G.SegB16_1
