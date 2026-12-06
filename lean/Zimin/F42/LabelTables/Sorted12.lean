import Zimin.F42.LabelTables.Tri12

/-!
# Label data — Sorted12: the order of the part Tri12 of the table tree

The triples of `Tri12` are strictly increasing, with their keys in
`[625829775, 689587788)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted12

theorem sorted : tsorted Tri12.sub 625829775 689587788 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted12
