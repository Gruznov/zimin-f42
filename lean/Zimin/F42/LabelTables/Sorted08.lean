import Zimin.F42.LabelTables.Tri08

/-!
# Label data — Sorted08: the order of the part Tri08 of the table tree

The triples of `Tri08` are strictly increasing, with their keys in
`[361665099, 434178691)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted08

theorem sorted : tsorted Tri08.sub 361665099 434178691 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted08
