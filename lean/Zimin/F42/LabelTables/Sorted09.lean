import Zimin.F42.LabelTables.Tri09

/-!
# Label data — Sorted09: the order of the part Tri09 of the table tree

The triples of `Tri09` are strictly increasing, with their keys in
`[434178691, 494994500)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted09

theorem sorted : tsorted Tri09.sub 434178691 494994500 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted09
