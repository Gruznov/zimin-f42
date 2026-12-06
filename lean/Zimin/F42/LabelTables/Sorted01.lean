import Zimin.F42.LabelTables.Tri01

/-!
# Label data — Sorted01: the order of the part Tri01 of the table tree

The triples of `Tri01` are strictly increasing, with their keys in
`[17458307, 50388113)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted01

theorem sorted : tsorted Tri01.sub 17458307 50388113 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted01
