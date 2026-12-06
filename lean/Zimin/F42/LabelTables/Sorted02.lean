import Zimin.F42.LabelTables.Tri02

/-!
# Label data — Sorted02: the order of the part Tri02 of the table tree

The triples of `Tri02` are strictly increasing, with their keys in
`[50388113, 82383564)` and the keys of its inner nodes within the same bounds — the bounds are the keys of
`triTree` around the part (`Tree`). `Tables` passes `sorted` to `triTree_sorted_of_parts`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Sorted02

theorem sorted : tsorted Tri02.sub 50388113 82383564 = true := by decide +kernel
end Zimin.F42.LabelTables.Sorted02
