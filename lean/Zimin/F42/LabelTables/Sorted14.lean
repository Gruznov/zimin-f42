import Zimin.F42.LabelTables.Tri14

/-!
# Label data — Sorted14: the order of the part Tri14 of the table tree

The triples of `Tri14` are strictly increasing, with their keys in
`[757413064, 807103045)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted14

theorem sorted : tsorted Tri14.sub 757413064 807103045 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted14
