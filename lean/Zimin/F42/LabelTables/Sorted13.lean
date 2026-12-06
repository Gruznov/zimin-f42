import Zimin.F42.LabelTables.Tri13

/-!
# Label data — Sorted13: the order of the part Tri13 of the table tree

The triples of `Tri13` are strictly increasing, with their keys in
`[689587788, 757413064)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted13

theorem sorted : tsorted Tri13.sub 689587788 757413064 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted13
