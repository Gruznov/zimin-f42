import Zimin.F42.LabelTables.Tri15

/-!
# Label data — Sorted15: the order of the part Tri15 of the table tree

The triples of `Tri15` are strictly increasing, with their keys in
`[807103045, 839342089)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted15

theorem sorted : tsorted Tri15.sub 807103045 839342089 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted15
