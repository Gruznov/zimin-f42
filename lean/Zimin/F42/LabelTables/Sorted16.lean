import Zimin.F42.LabelTables.Tri16

/-!
# Label data — Sorted16: the order of the part Tri16 of the table tree

The triples of `Tri16` are strictly increasing, with their keys in
`[839342089, 876633997)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted16

theorem sorted : tsorted Tri16.sub 839342089 876633997 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted16
