import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B20_50899
import Zimin.F42.Z3Tree.Checks.B20_50963
import Zimin.F42.Z3Tree.Checks.B20_51027
import Zimin.F42.Z3Tree.Checks.B20_51091
import Zimin.F42.Z3Tree.Checks.B20_51155
import Zimin.F42.Z3Tree.Checks.B20_51219
import Zimin.F42.Z3Tree.Checks.B20_51283
import Zimin.F42.Z3Tree.Checks.B20_51347
import Zimin.F42.Z3Tree.Checks.B20_51411
import Zimin.F42.Z3Tree.Checks.B20_51475
import Zimin.F42.Z3Tree.Checks.B20_51539
import Zimin.F42.Z3Tree.Checks.B20_51603
import Zimin.F42.Z3Tree.Checks.B20_51667
import Zimin.F42.Z3Tree.Checks.B20_51731
import Zimin.F42.Z3Tree.Checks.B20_51795
import Zimin.F42.Z3Tree.Checks.B20_51859
import Zimin.F42.Z3Tree.Checks.B20_51923
import Zimin.F42.Z3Tree.Checks.B20_51987
import Zimin.F42.Z3Tree.Checks.B20_52051
import Zimin.F42.Z3Tree.Checks.B20_52115
import Zimin.F42.Z3Tree.Checks.B20_52179
import Zimin.F42.Z3Tree.Checks.B20_52243
import Zimin.F42.Z3Tree.Checks.B20_52307
import Zimin.F42.Z3Tree.Checks.B20_52371

/-!
# Boundary and dictionary — G.SegB21_3: the check (C) and the pairs of the group SegB21_3

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 24
pieces, IDs 50899 … 52434, 1776 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB21_3
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B20_50899 : (List.range' 50899 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50899.desc k)) = true := by decide +kernel
theorem cuts_B20_50963 : (List.range' 50963 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_50963.desc k)) = true := by decide +kernel
theorem cuts_B20_51027 : (List.range' 51027 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51027.desc k)) = true := by decide +kernel
theorem cuts_B20_51091 : (List.range' 51091 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51091.desc k)) = true := by decide +kernel
theorem cuts_B20_51155 : (List.range' 51155 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51155.desc k)) = true := by decide +kernel
theorem cuts_B20_51219 : (List.range' 51219 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51219.desc k)) = true := by decide +kernel
theorem cuts_B20_51283 : (List.range' 51283 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51283.desc k)) = true := by decide +kernel
theorem cuts_B20_51347 : (List.range' 51347 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51347.desc k)) = true := by decide +kernel
theorem cuts_B20_51411 : (List.range' 51411 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51411.desc k)) = true := by decide +kernel
theorem cuts_B20_51475 : (List.range' 51475 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51475.desc k)) = true := by decide +kernel
theorem cuts_B20_51539 : (List.range' 51539 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51539.desc k)) = true := by decide +kernel
theorem cuts_B20_51603 : (List.range' 51603 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51603.desc k)) = true := by decide +kernel
theorem cuts_B20_51667 : (List.range' 51667 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51667.desc k)) = true := by decide +kernel
theorem cuts_B20_51731 : (List.range' 51731 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51731.desc k)) = true := by decide +kernel
theorem cuts_B20_51795 : (List.range' 51795 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51795.desc k)) = true := by decide +kernel
theorem cuts_B20_51859 : (List.range' 51859 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51859.desc k)) = true := by decide +kernel
theorem cuts_B20_51923 : (List.range' 51923 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51923.desc k)) = true := by decide +kernel
theorem cuts_B20_51987 : (List.range' 51987 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_51987.desc k)) = true := by decide +kernel
theorem cuts_B20_52051 : (List.range' 52051 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52051.desc k)) = true := by decide +kernel
theorem cuts_B20_52115 : (List.range' 52115 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52115.desc k)) = true := by decide +kernel
theorem cuts_B20_52179 : (List.range' 52179 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52179.desc k)) = true := by decide +kernel
theorem cuts_B20_52243 : (List.range' 52243 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52243.desc k)) = true := by decide +kernel
theorem cuts_B20_52307 : (List.range' 52307 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52307.desc k)) = true := by decide +kernel
theorem cuts_B20_52371 : (List.range' 52371 64).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B20_52371.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B20_50899.desc 50899 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_50963.desc 50963 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51027.desc 51027 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51091.desc 51091 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51155.desc 51155 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51219.desc 51219 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51283.desc 51283 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51347.desc 51347 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51411.desc 51411 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51475.desc 51475 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51539.desc 51539 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51603.desc 51603 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51667.desc 51667 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51731.desc 51731 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51795.desc 51795 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51859.desc 51859 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51923.desc 51923 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_51987.desc 51987 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52051.desc 52051 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52115.desc 52115 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52179.desc 52179 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52243.desc 52243 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52307.desc 52307 64 ++ (entriesOf wordAt3 Z3Tree.Checks.B20_52371.desc 52371 64)))))))))))))))))))))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 50899 52435 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50899.desc 62275 50899 64 Z3Tree.Checks.B20_50899.chunk_checked hfree) (csem_of_cuts cuts_B20_50899))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_50963.desc 62275 50963 64 Z3Tree.Checks.B20_50963.chunk_checked hfree) (csem_of_cuts cuts_B20_50963))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51027.desc 62275 51027 64 Z3Tree.Checks.B20_51027.chunk_checked hfree) (csem_of_cuts cuts_B20_51027))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51091.desc 62275 51091 64 Z3Tree.Checks.B20_51091.chunk_checked hfree) (csem_of_cuts cuts_B20_51091))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51155.desc 62275 51155 64 Z3Tree.Checks.B20_51155.chunk_checked hfree) (csem_of_cuts cuts_B20_51155))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51219.desc 62275 51219 64 Z3Tree.Checks.B20_51219.chunk_checked hfree) (csem_of_cuts cuts_B20_51219))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51283.desc 62275 51283 64 Z3Tree.Checks.B20_51283.chunk_checked hfree) (csem_of_cuts cuts_B20_51283))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51347.desc 62275 51347 64 Z3Tree.Checks.B20_51347.chunk_checked hfree) (csem_of_cuts cuts_B20_51347))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51411.desc 62275 51411 64 Z3Tree.Checks.B20_51411.chunk_checked hfree) (csem_of_cuts cuts_B20_51411))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51475.desc 62275 51475 64 Z3Tree.Checks.B20_51475.chunk_checked hfree) (csem_of_cuts cuts_B20_51475))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51539.desc 62275 51539 64 Z3Tree.Checks.B20_51539.chunk_checked hfree) (csem_of_cuts cuts_B20_51539))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51603.desc 62275 51603 64 Z3Tree.Checks.B20_51603.chunk_checked hfree) (csem_of_cuts cuts_B20_51603))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51667.desc 62275 51667 64 Z3Tree.Checks.B20_51667.chunk_checked hfree) (csem_of_cuts cuts_B20_51667))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51731.desc 62275 51731 64 Z3Tree.Checks.B20_51731.chunk_checked hfree) (csem_of_cuts cuts_B20_51731))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51795.desc 62275 51795 64 Z3Tree.Checks.B20_51795.chunk_checked hfree) (csem_of_cuts cuts_B20_51795))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51859.desc 62275 51859 64 Z3Tree.Checks.B20_51859.chunk_checked hfree) (csem_of_cuts cuts_B20_51859))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51923.desc 62275 51923 64 Z3Tree.Checks.B20_51923.chunk_checked hfree) (csem_of_cuts cuts_B20_51923))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_51987.desc 62275 51987 64 Z3Tree.Checks.B20_51987.chunk_checked hfree) (csem_of_cuts cuts_B20_51987))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52051.desc 62275 52051 64 Z3Tree.Checks.B20_52051.chunk_checked hfree) (csem_of_cuts cuts_B20_52051))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52115.desc 62275 52115 64 Z3Tree.Checks.B20_52115.chunk_checked hfree) (csem_of_cuts cuts_B20_52115))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52179.desc 62275 52179 64 Z3Tree.Checks.B20_52179.chunk_checked hfree) (csem_of_cuts cuts_B20_52179))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52243.desc 62275 52243 64 Z3Tree.Checks.B20_52243.chunk_checked hfree) (csem_of_cuts cuts_B20_52243))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_all Z3Tree.Checks.B20_52307.desc 62275 52307 64 Z3Tree.Checks.B20_52307.chunk_checked hfree) (csem_of_cuts cuts_B20_52307))
    (bsem_mk (psem_of_all Z3Tree.Checks.B20_52371.desc 62275 52371 64 Z3Tree.Checks.B20_52371.chunk_checked hfree) (csem_of_cuts cuts_B20_52371))))))))))))))))))))))))
end Zimin.F42.LabelDictionary.G.SegB21_3
