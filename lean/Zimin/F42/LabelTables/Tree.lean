import Zimin.F42.LabelTables.Tri00
import Zimin.F42.LabelTables.Tri01
import Zimin.F42.LabelTables.Tri02
import Zimin.F42.LabelTables.Tri03
import Zimin.F42.LabelTables.Tri04
import Zimin.F42.LabelTables.Tri05
import Zimin.F42.LabelTables.Tri06
import Zimin.F42.LabelTables.Tri07
import Zimin.F42.LabelTables.Tri08
import Zimin.F42.LabelTables.Tri09
import Zimin.F42.LabelTables.Tri10
import Zimin.F42.LabelTables.Tri11
import Zimin.F42.LabelTables.Tri12
import Zimin.F42.LabelTables.Tri13
import Zimin.F42.LabelTables.Tri14
import Zimin.F42.LabelTables.Tri15
import Zimin.F42.LabelTables.Tri16
import Zimin.F42.LabelTables.Tri17
import Zimin.F42.LabelTables.Tri18

/-!
# Label data — Tree: the table tree over `Tri00 … Tri18` and the glue of its order

`triTree` — the table tree of `Tables`: a right
chain over the 19 parts, each node keyed by the first key of its right part. `triTree_sorted_of_parts` gives the
order of the whole tree, `tsorted triTree 0 1073741824 = true`, from the order of each part within the keys around it
(19 explicit premises) and the bounds of the 18 internal nodes on the real keys (`decide` on numbers). `Tables`
applies it to the theorems of `Sorted00 … Sorted18`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables

def triTree : TTree := .node 17458307 Tri00.sub (.node 50388113 Tri01.sub (.node 82383564 Tri02.sub (.node 117127816 Tri03.sub (.node 172057419 Tri04.sub (.node 231415885 Tri05.sub (.node 306978821 Tri06.sub (.node 361665099 Tri07.sub (.node 434178691 Tri08.sub (.node 494994500 Tri09.sub (.node 571006094 Tri10.sub (.node 625829775 Tri11.sub (.node 689587788 Tri12.sub (.node 757413064 Tri13.sub (.node 807103045 Tri14.sub (.node 839342089 Tri15.sub (.node 876633997 Tri16.sub (.node 908480777 Tri17.sub Tri18.sub)))))))))))))))))

/-- The order of a node with the key `k` between the bounds `lo` and `hi`: `lo ≤ k ≤ hi`, the keys of its left part
are in `[lo, k)` and those of its right part in `[k, hi)`. -/
theorem tsorted_node {k : ℕ} {l r : TTree} {lo hi : ℕ} (hk : lo ≤ k ∧ k ≤ hi) (hl : tsorted l lo k = true)
    (hr : tsorted r k hi = true) : tsorted (.node k l r) lo hi = true := by
  simp only [tsorted, hl, hr, Bool.and_true, decide_eq_true_eq]
  exact hk

/-- The order of the table tree from the order of its 19 parts within the keys around them. -/
theorem triTree_sorted_of_parts
    (h00 : tsorted Tri00.sub 0 17458307 = true)
    (h01 : tsorted Tri01.sub 17458307 50388113 = true)
    (h02 : tsorted Tri02.sub 50388113 82383564 = true)
    (h03 : tsorted Tri03.sub 82383564 117127816 = true)
    (h04 : tsorted Tri04.sub 117127816 172057419 = true)
    (h05 : tsorted Tri05.sub 172057419 231415885 = true)
    (h06 : tsorted Tri06.sub 231415885 306978821 = true)
    (h07 : tsorted Tri07.sub 306978821 361665099 = true)
    (h08 : tsorted Tri08.sub 361665099 434178691 = true)
    (h09 : tsorted Tri09.sub 434178691 494994500 = true)
    (h10 : tsorted Tri10.sub 494994500 571006094 = true)
    (h11 : tsorted Tri11.sub 571006094 625829775 = true)
    (h12 : tsorted Tri12.sub 625829775 689587788 = true)
    (h13 : tsorted Tri13.sub 689587788 757413064 = true)
    (h14 : tsorted Tri14.sub 757413064 807103045 = true)
    (h15 : tsorted Tri15.sub 807103045 839342089 = true)
    (h16 : tsorted Tri16.sub 839342089 876633997 = true)
    (h17 : tsorted Tri17.sub 876633997 908480777 = true)
    (h18 : tsorted Tri18.sub 908480777 1073741824 = true) :
    tsorted triTree 0 1073741824 = true :=
  tsorted_node (by decide) h00
    (tsorted_node (by decide) h01
    (tsorted_node (by decide) h02
    (tsorted_node (by decide) h03
    (tsorted_node (by decide) h04
    (tsorted_node (by decide) h05
    (tsorted_node (by decide) h06
    (tsorted_node (by decide) h07
    (tsorted_node (by decide) h08
    (tsorted_node (by decide) h09
    (tsorted_node (by decide) h10
    (tsorted_node (by decide) h11
    (tsorted_node (by decide) h12
    (tsorted_node (by decide) h13
    (tsorted_node (by decide) h14
    (tsorted_node (by decide) h15
    (tsorted_node (by decide) h16
    (tsorted_node (by decide) h17 h18)))))))))))))))))
end Zimin.F42.LabelTables
