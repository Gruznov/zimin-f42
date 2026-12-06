import Zimin.F42.LabelTables.Tri04

/-!
# Label data — Sorted04: the order of the part Tri04 of the table tree

The triples of `Tri04` are strictly increasing, with their keys in
`[117127816, 172057419)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted04

theorem sorted : tsorted Tri04.sub 117127816 172057419 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted04
