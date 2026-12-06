import Zimin.F42.LabelTables.Tri07

/-!
# Label data — Sorted07: the order of the part Tri07 of the table tree

The triples of `Tri07` are strictly increasing, with their keys in
`[306978821, 361665099)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted07

theorem sorted : tsorted Tri07.sub 306978821 361665099 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted07
