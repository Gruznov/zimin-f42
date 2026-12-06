import Zimin.F42.LabelDictionary.G.SegB25_0
import Zimin.F42.LabelTables.Tables

/-!
# Label data — W.SegB25_0: the pass over the boundary pairs and the free words of the group SegB25_0

`dom`: every pair `(L, z)` of `G.SegB25_0.segEntries` (the pairs of the IDs
72391 … 73158, part of `boundaryEntries`) passes `domRow`: `z` is a label, `|L| − |z| + 1` is at most its `g`, and every
label `y` with `y.tail <+: L.dropLast` gives a triple of the table. `tl`: every word `wordAt3 k` of these IDs passes
`tailRow`. The descriptors are those of the check modules of the group; nothing is recognised again.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.W.SegB25_0
open Z3Full

theorem dom : LabelDictionary.G.SegB25_0.segEntries.all (domRow rdict triTree) = true := by decide +kernel
theorem tl : (List.range' 72391 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.W.SegB25_0
