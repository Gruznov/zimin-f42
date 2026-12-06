import Zimin.F42.BlockCatalogue.UpperBlocks.B1744_1751.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1744_1751
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk27776 {r : LabelGraph.Row} (h : r ∈ r027776) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk27904 {r : LabelGraph.Row} (h : r ∈ r027904) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem src1744 : rows1744 = (r027776.drop 35).take 14 := by decide +kernel
theorem actual1744 (r : LabelGraph.Row) (hr : r ∈ rows1744) : r ∈ blockRows := by
  rw [src1744] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1745 : rows1745 = (r027776.drop 49).take 14 := by decide +kernel
theorem actual1745 (r : LabelGraph.Row) (hr : r ∈ rows1745) : r ∈ blockRows := by
  rw [src1745] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1746 : rows1746 = (r027776.drop 63).take 14 := by decide +kernel
theorem actual1746 (r : LabelGraph.Row) (hr : r ∈ rows1746) : r ∈ blockRows := by
  rw [src1746] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1747 : rows1747 = (r027776.drop 77).take 14 := by decide +kernel
theorem actual1747 (r : LabelGraph.Row) (hr : r ∈ rows1747) : r ∈ blockRows := by
  rw [src1747] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1748 : rows1748 = (r027776.drop 91).take 14 := by decide +kernel
theorem actual1748 (r : LabelGraph.Row) (hr : r ∈ rows1748) : r ∈ blockRows := by
  rw [src1748] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1749 : rows1749 = (r027776.drop 105).take 11 := by decide +kernel
theorem actual1749 (r : LabelGraph.Row) (hr : r ∈ rows1749) : r ∈ blockRows := by
  rw [src1749] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1750 : rows1750 = (r027776.drop 116).take 12 ++ (r027904.drop 0).take 3 := by decide +kernel
theorem actual1750 (r : LabelGraph.Row) (hr : r ∈ rows1750) : r ∈ blockRows := by
  rw [src1750] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27776 (mem_slice rfl h)) (fun h => chunk27904 (mem_slice rfl h))

private theorem src1751 : rows1751 = (r027904.drop 3).take 15 := by decide +kernel
theorem actual1751 (r : LabelGraph.Row) (hr : r ∈ rows1751) : r ∈ blockRows := by
  rw [src1751] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1752 : rows1752 = (r027904.drop 18).take 11 := by decide +kernel
theorem actual1752 (r : LabelGraph.Row) (hr : r ∈ rows1752) : r ∈ blockRows := by
  rw [src1752] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1753 : rows1753 = (r027904.drop 29).take 14 := by decide +kernel
theorem actual1753 (r : LabelGraph.Row) (hr : r ∈ rows1753) : r ∈ blockRows := by
  rw [src1753] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1754 : rows1754 = (r027904.drop 43).take 14 := by decide +kernel
theorem actual1754 (r : LabelGraph.Row) (hr : r ∈ rows1754) : r ∈ blockRows := by
  rw [src1754] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1755 : rows1755 = (r027904.drop 57).take 14 := by decide +kernel
theorem actual1755 (r : LabelGraph.Row) (hr : r ∈ rows1755) : r ∈ blockRows := by
  rw [src1755] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1756 : rows1756 = (r027904.drop 71).take 14 := by decide +kernel
theorem actual1756 (r : LabelGraph.Row) (hr : r ∈ rows1756) : r ∈ blockRows := by
  rw [src1756] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1757 : rows1757 = (r027904.drop 85).take 14 := by decide +kernel
theorem actual1757 (r : LabelGraph.Row) (hr : r ∈ rows1757) : r ∈ blockRows := by
  rw [src1757] at hr
  exact chunk27904 (mem_slice rfl hr)

theorem refl1744 : ∀ r ∈ rows1744, ∃ q ∈ rows1757, MirrorRow r q :=
  reflectRow_reached rows1744 rows1757 (by decide +kernel)

theorem refl1745 : ∀ r ∈ rows1745, ∃ q ∈ rows1756, MirrorRow r q :=
  reflectRow_reached rows1745 rows1756 (by decide +kernel)

theorem refl1746 : ∀ r ∈ rows1746, ∃ q ∈ rows1755, MirrorRow r q :=
  reflectRow_reached rows1746 rows1755 (by decide +kernel)

theorem refl1747 : ∀ r ∈ rows1747, ∃ q ∈ rows1754, MirrorRow r q :=
  reflectRow_reached rows1747 rows1754 (by decide +kernel)

theorem refl1748 : ∀ r ∈ rows1748, ∃ q ∈ rows1753, MirrorRow r q :=
  reflectRow_reached rows1748 rows1753 (by decide +kernel)

theorem refl1749 : ∀ r ∈ rows1749, ∃ q ∈ rows1752, MirrorRow r q :=
  reflectRow_reached rows1749 rows1752 (by decide +kernel)

theorem refl1750 : ∀ r ∈ rows1750, ∃ q ∈ rows1751, MirrorRow r q :=
  reflectRow_reached rows1750 rows1751 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1744 : RangePair 1744 1745 :=
  onePair 1744 (pair_covered ret_all_complete scope ranks1744 linked (by decide +kernel) 1744 22 (by decide)
    rows1744 rows1757 actual1744 actual1757 refl1744 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1744))

private theorem pair1745 : RangePair 1745 1746 :=
  onePair 1745 (pair_covered ret_all_complete scope ranks1745 linked (by decide +kernel) 1745 22 (by decide)
    rows1745 rows1756 actual1745 actual1756 refl1745 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1745))

private theorem pair1746 : RangePair 1746 1747 :=
  onePair 1746 (pair_covered ret_all_complete scope ranks1746 linked (by decide +kernel) 1746 22 (by decide)
    rows1746 rows1755 actual1746 actual1755 refl1746 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1746))

private theorem pair1747 : RangePair 1747 1748 :=
  onePair 1747 (pair_covered ret_all_complete scope ranks1747 linked (by decide +kernel) 1747 22 (by decide)
    rows1747 rows1754 actual1747 actual1754 refl1747 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1747))

private theorem pair1748 : RangePair 1748 1749 :=
  onePair 1748 (pair_covered ret_all_complete scope ranks1748 linked (by decide +kernel) 1748 22 (by decide)
    rows1748 rows1753 actual1748 actual1753 refl1748 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1748))

private theorem pair1749 : RangePair 1749 1750 :=
  onePair 1749 (pair_covered ret_all_complete scope ranks1749 linked (by decide +kernel) 1749 22 (by decide)
    rows1749 rows1752 actual1749 actual1752 refl1749 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1749))

private theorem pair1750 : RangePair 1750 1751 :=
  onePair 1750 (pair_covered ret_all_complete scope ranks1750 linked (by decide +kernel) 1750 22 (by decide)
    rows1750 rows1751 actual1750 actual1751 refl1750 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1750))

theorem complete : RangePair 1744 1751 := 
  (joinPair (joinPair pair1744 (joinPair pair1745 pair1746)) (joinPair (joinPair pair1747 pair1748) (joinPair pair1749 pair1750)))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1744_1751
