import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Full.Checks.Branch29_0
import Zimin.F42.Z3FullCover.Checks.Br29R_1a
import Zimin.F42.Z3FullCover.Checks.Br29R_1b
import Zimin.F42.Z3FullCover.Checks.Br29R_2a
import Zimin.F42.Z3FullCover.Checks.Br29R_2b

/-!
# Boundary and dictionary — G.Term: the check (C) and the pairs of the 48 words of length 28

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. In the
terminal check modules `Branch29_0`, `Br29R_1a`, `Br29R_1b`, `Br29R_2a` and `Br29R_2b` every branch is a cut (`K = 0`).
5 pieces, IDs 77333 … 77380, 96 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.Term
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_Branch29_0 : (List.range' 77333 16).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_Br29R_1a : (List.range' 77349 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_Br29R_1b : (List.range' 77357 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_Br29R_2a : (List.range' 77365 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
theorem cuts_Br29R_2b : (List.range' 77373 8).all (fun k => cutsIn Dict.dict (br3N k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 br3N 77333 16 ++ (entriesOf wordAt3 br3N 77349 8 ++ (entriesOf wordAt3 br3N 77357 8 ++ (entriesOf wordAt3 br3N 77365 8 ++ (entriesOf wordAt3 br3N 77373 8))))
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 77333 77381 segEntries :=
  bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 0 77333 16 Z3Full.Checks.Branch29_0.chunk_checked hfree) (csem_of_cuts cuts_Branch29_0))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 0 77349 8 Z3Full.CoverChecks.Br29R_1a.chunk_checked hfree) (csem_of_cuts cuts_Br29R_1a))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 0 77357 8 Z3Full.CoverChecks.Br29R_1b.chunk_checked hfree) (csem_of_cuts cuts_Br29R_1b))
    (bsem_append (by omega) (by omega) (bsem_mk (psem_of_brOkKN 0 77365 8 Z3Full.CoverChecks.Br29R_2a.chunk_checked hfree) (csem_of_cuts cuts_Br29R_2a))
    (bsem_mk (psem_of_brOkKN 0 77373 8 Z3Full.CoverChecks.Br29R_2b.chunk_checked hfree) (csem_of_cuts cuts_Br29R_2b)))))
end Zimin.F42.LabelDictionary.G.Term
