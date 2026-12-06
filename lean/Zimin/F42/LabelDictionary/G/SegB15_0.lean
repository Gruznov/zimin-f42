import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B14_06703
import Zimin.F42.Z3Tree.Checks.B14_06831
import Zimin.F42.Z3Tree.Checks.B14_06959
import Zimin.F42.Z3Tree.Checks.B14_07087
import Zimin.F42.Z3Tree.Checks.B14_07215
import Zimin.F42.Z3Tree.Checks.B14_07343
import Zimin.F42.Z3Tree.Checks.B14_07471
import Zimin.F42.Z3Tree.Checks.B14_07599
import Zimin.F42.Z3Tree.Checks.B14_07727
import Zimin.F42.Z3Tree.Checks.B14_07855
import Zimin.F42.Z3Tree.Checks.B14_07983
import Zimin.F42.Z3Tree.Checks.B14_08111
import Zimin.F42.Z3Tree.Checks.B14_08239
import Zimin.F42.Z3Tree.Checks.B14_08367
import Zimin.F42.Z3Tree.Checks.B14_08495
import Zimin.F42.Z3Tree.Checks.B14_08623
import Zimin.F42.Z3Tree.Checks.B14_08751
import Zimin.F42.Z3Tree.Checks.B14_08879
import Zimin.F42.Z3Tree.Checks.B14_09007
import Zimin.F42.Z3Tree.Checks.B14_09135
import Zimin.F42.Z3Tree.Checks.B14_09263
import Zimin.F42.Z3Tree.Checks.B14_09391
import Zimin.F42.Z3Tree.Checks.B14_09519
import Zimin.F42.Z3Tree.Checks.B14_09647

/-!
# Boundary and dictionary — G.SegB15_0: the check (C) and the pairs of the group SegB15_0

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 6703 … 9774, 1933 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB15_0
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B14_06703 : (List.range' 6703 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_06703.desc k)) = true := by decide +kernel
theorem cuts_B14_06831 : (List.range' 6831 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_06831.desc k)) = true := by decide +kernel
theorem cuts_B14_06959 : (List.range' 6959 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_06959.desc k)) = true := by decide +kernel
theorem cuts_B14_07087 : (List.range' 7087 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07087.desc k)) = true := by decide +kernel
theorem cuts_B14_07215 : (List.range' 7215 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07215.desc k)) = true := by decide +kernel
theorem cuts_B14_07343 : (List.range' 7343 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07343.desc k)) = true := by decide +kernel
theorem cuts_B14_07471 : (List.range' 7471 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07471.desc k)) = true := by decide +kernel
theorem cuts_B14_07599 : (List.range' 7599 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07599.desc k)) = true := by decide +kernel
theorem cuts_B14_07727 : (List.range' 7727 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07727.desc k)) = true := by decide +kernel
theorem cuts_B14_07855 : (List.range' 7855 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07855.desc k)) = true := by decide +kernel
theorem cuts_B14_07983 : (List.range' 7983 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_07983.desc k)) = true := by decide +kernel
theorem cuts_B14_08111 : (List.range' 8111 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_08111.desc k)) = true := by decide +kernel
theorem cuts_B14_08239 : (List.range' 8239 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_08239.desc k)) = true := by decide +kernel
theorem cuts_B14_08367 : (List.range' 8367 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_08367.desc k)) = true := by decide +kernel
theorem cuts_B14_08495 : (List.range' 8495 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_08495.desc k)) = true := by decide +kernel
theorem cuts_B14_08623 : (List.range' 8623 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_08623.desc k)) = true := by decide +kernel
theorem cuts_B14_08751 : (List.range' 8751 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_08751.desc k)) = true := by decide +kernel
theorem cuts_B14_08879 : (List.range' 8879 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_08879.desc k)) = true := by decide +kernel
theorem cuts_B14_09007 : (List.range' 9007 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09007.desc k)) = true := by decide +kernel
theorem cuts_B14_09135 : (List.range' 9135 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09135.desc k)) = true := by decide +kernel
theorem cuts_B14_09263 : (List.range' 9263 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09263.desc k)) = true := by decide +kernel
theorem cuts_B14_09391 : (List.range' 9391 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09391.desc k)) = true := by decide +kernel
theorem cuts_B14_09519 : (List.range' 9519 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09519.desc k)) = true := by decide +kernel
theorem cuts_B14_09647 : (List.range' 9647 128).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B14_09647.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B14_06703.desc 6703 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_06831.desc 6831 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_06959.desc 6959 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07087.desc 7087 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07215.desc 7215 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07343.desc 7343 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07471.desc 7471 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07599.desc 7599 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07727.desc 7727 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07855.desc 7855 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_07983.desc 7983 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_08111.desc 8111 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_08239.desc 8239 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_08367.desc 8367 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_08495.desc 8495 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_08623.desc 8623 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_08751.desc 8751 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_08879.desc 8879 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_09007.desc 9007 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_09135.desc 9135 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_09263.desc 9263 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_09391.desc 9391 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_09519.desc 9519 128 ++ (entriesOf wordAt3 Z3Tree.Checks.B14_09647.desc 9647 128)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 6703 9775 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_06703.desc 15115 6703 128 Z3Tree.Checks.B14_06703.chunk_checked hfree) (csem_of_cuts cuts_B14_06703))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_06831.desc 15115 6831 128 Z3Tree.Checks.B14_06831.chunk_checked hfree) (csem_of_cuts cuts_B14_06831))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_06959.desc 15115 6959 128 Z3Tree.Checks.B14_06959.chunk_checked hfree) (csem_of_cuts cuts_B14_06959))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07087.desc 15115 7087 128 Z3Tree.Checks.B14_07087.chunk_checked hfree) (csem_of_cuts cuts_B14_07087))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07215.desc 15115 7215 128 Z3Tree.Checks.B14_07215.chunk_checked hfree) (csem_of_cuts cuts_B14_07215))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07343.desc 15115 7343 128 Z3Tree.Checks.B14_07343.chunk_checked hfree) (csem_of_cuts cuts_B14_07343))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07471.desc 15115 7471 128 Z3Tree.Checks.B14_07471.chunk_checked hfree) (csem_of_cuts cuts_B14_07471))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07599.desc 15115 7599 128 Z3Tree.Checks.B14_07599.chunk_checked hfree) (csem_of_cuts cuts_B14_07599))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07727.desc 15115 7727 128 Z3Tree.Checks.B14_07727.chunk_checked hfree) (csem_of_cuts cuts_B14_07727))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07855.desc 15115 7855 128 Z3Tree.Checks.B14_07855.chunk_checked hfree) (csem_of_cuts cuts_B14_07855))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_07983.desc 15115 7983 128 Z3Tree.Checks.B14_07983.chunk_checked hfree) (csem_of_cuts cuts_B14_07983))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_08111.desc 15115 8111 128 Z3Tree.Checks.B14_08111.chunk_checked hfree) (csem_of_cuts cuts_B14_08111))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_08239.desc 15115 8239 128 Z3Tree.Checks.B14_08239.chunk_checked hfree) (csem_of_cuts cuts_B14_08239))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_08367.desc 15115 8367 128 Z3Tree.Checks.B14_08367.chunk_checked hfree) (csem_of_cuts cuts_B14_08367))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_08495.desc 15115 8495 128 Z3Tree.Checks.B14_08495.chunk_checked hfree) (csem_of_cuts cuts_B14_08495))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_08623.desc 15115 8623 128 Z3Tree.Checks.B14_08623.chunk_checked hfree) (csem_of_cuts cuts_B14_08623))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_08751.desc 15115 8751 128 Z3Tree.Checks.B14_08751.chunk_checked hfree) (csem_of_cuts cuts_B14_08751))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_08879.desc 15115 8879 128 Z3Tree.Checks.B14_08879.chunk_checked hfree) (csem_of_cuts cuts_B14_08879))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_09007.desc 15115 9007 128 Z3Tree.Checks.B14_09007.chunk_checked hfree) (csem_of_cuts cuts_B14_09007))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_09135.desc 15115 9135 128 Z3Tree.Checks.B14_09135.chunk_checked hfree) (csem_of_cuts cuts_B14_09135))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_09263.desc 15115 9263 128 Z3Tree.Checks.B14_09263.chunk_checked hfree) (csem_of_cuts cuts_B14_09263))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_09391.desc 15115 9391 128 Z3Tree.Checks.B14_09391.chunk_checked hfree) (csem_of_cuts cuts_B14_09391))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B14_09519.desc 15115 9519 128 Z3Tree.Checks.B14_09519.chunk_checked hfree) (csem_of_cuts cuts_B14_09519))
    (bsem_mk (psem_of_all Z3Tree.Checks.B14_09647.desc 15115 9647 128 Z3Tree.Checks.B14_09647.chunk_checked hfree) (csem_of_cuts cuts_B14_09647))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB15_0
