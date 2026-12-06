import Zimin.F42.LabelTables.Tri03

/-!
# Label data — Sorted03: the order of the part Tri03 of the table tree

The triples of `Tri03` are strictly increasing, with their keys in
`[82383564, 117127816)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted03

theorem sorted : tsorted Tri03.sub 82383564 117127816 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted03
