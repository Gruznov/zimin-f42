import Zimin.F42.LabelDictionary.G.Term
import Zimin.F42.LabelTables.Tables

/-!
# Label data — W.Term: the pass over the boundary pairs and the free words of the group Term

`dom`: every pair `(L, z)` of `G.Term.segEntries` (the pairs of the IDs
77333 … 77380, part of `boundaryEntries`) passes `domRow`: `z` is a label, `|L| − |z| + 1` is at most its `g`, and every
label `y` with `y.tail <+: L.dropLast` gives a triple of the table. `tl`: every word `wordAt3 k` of these IDs passes
`tailRow`. The descriptors are those of the check modules of the group; nothing is recognised again.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.W.Term
open Z3Full

theorem dom : LabelDictionary.G.Term.segEntries.all (domRow rdict triTree) = true := by decide +kernel
theorem tl : (List.range' 77333 48).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.W.Term
