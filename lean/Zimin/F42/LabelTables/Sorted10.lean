import Zimin.F42.LabelTables.Tri10

/-!
# Label data — Sorted10: the order of the part Tri10 of the table tree

The triples of `Tri10` are strictly increasing, with their keys in
`[494994500, 571006094)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted10

theorem sorted : tsorted Tri10.sub 494994500 571006094 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted10
