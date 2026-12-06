import Zimin.F42.LabelDictionary.Assembly
import Zimin.F42.LabelDictionary.Bridge
import Zimin.F42.LabelDictionary.Dict
import Zimin.F42.Z3Tree.Checks.B16_21259

/-!
# Boundary and dictionary — G.SegB17_2: the check (C) and the pairs of the group SegB17_2

The check (C): every shortest suffix stored in the cut descriptors of the listed check modules lies in the dictionary
trie (`cutsIn`, one `decide +kernel` per module). Only the descriptors are read; no branch is recognised again. `bsem` —
the pair semantics of the whole group from `chunk_checked` facts (`Bridge`) together with (C), glued in ID order. 1
pieces, IDs 21259 … 21352, 71 cut slots.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelDictionary.G.SegB17_2
open Words Z3Upto11 Z3Full Z3Tree.SemFull

theorem cuts_B16_21259 : (List.range' 21259 94).all (fun k => cutsIn Dict.dict (Z3Tree.Checks.B16_21259.desc k)) = true := by decide +kernel
def segEntries : List (Word × Word) :=
  entriesOf wordAt3 Z3Tree.Checks.B16_21259.desc 21259 94
theorem bsem (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) : BSem wordAt3 Dict.dict 21259 21353 segEntries :=
  bsem_mk (psem_of_all Z3Tree.Checks.B16_21259.desc 28897 21259 94 Z3Tree.Checks.B16_21259.chunk_checked hfree) (csem_of_cuts cuts_B16_21259)
end Zimin.F42.LabelDictionary.G.SegB17_2
