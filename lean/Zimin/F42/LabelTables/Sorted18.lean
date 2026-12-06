import Zimin.F42.LabelTables.Tri18

/-!
# Label data — Sorted18: the order of the part Tri18 of the table tree

The triples of `Tri18` are strictly increasing, with their keys in
`[908480777, 1073741824)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted18

theorem sorted : tsorted Tri18.sub 908480777 1073741824 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted18
