import Zimin.F42.LabelTables.Tri05

/-!
# Label data — Sorted05: the order of the part Tri05 of the table tree

The triples of `Tri05` are strictly increasing, with their keys in
`[172057419, 231415885)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted05

theorem sorted : tsorted Tri05.sub 172057419 231415885 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted05
