import Zimin.F42.LabelTables.Tri00

/-!
# Label data — Sorted00: the order of the part Tri00 of the table tree

The triples of `Tri00` are strictly increasing, with their keys in
`[0, 17458307)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted00

theorem sorted : tsorted Tri00.sub 0 17458307 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted00
