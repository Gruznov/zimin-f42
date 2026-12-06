import Zimin.F42.BlockCatalogue.UpperBlocks.B1725_1744.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1725_1744
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk27392 {r : LabelGraph.Row} (h : r ∈ r027392) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk27520 {r : LabelGraph.Row} (h : r ∈ r027520) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk27648 {r : LabelGraph.Row} (h : r ∈ r027648) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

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

private theorem chunk28032 {r : LabelGraph.Row} (h : r ∈ r028032) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28160 {r : LabelGraph.Row} (h : r ∈ r028160) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28288 {r : LabelGraph.Row} (h : r ∈ r028288) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem src1725 : rows1725 = (r027392.drop 115).take 13 ++ (r027520.drop 0).take 1 := by decide +kernel
theorem actual1725 (r : LabelGraph.Row) (hr : r ∈ rows1725) : r ∈ blockRows := by
  rw [src1725] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27392 (mem_slice rfl h)) (fun h => chunk27520 (mem_slice rfl h))

private theorem src1726 : rows1726 = (r027520.drop 1).take 14 := by decide +kernel
theorem actual1726 (r : LabelGraph.Row) (hr : r ∈ rows1726) : r ∈ blockRows := by
  rw [src1726] at hr
  exact chunk27520 (mem_slice rfl hr)

private theorem src1727 : rows1727 = (r027520.drop 15).take 11 := by decide +kernel
theorem actual1727 (r : LabelGraph.Row) (hr : r ∈ rows1727) : r ∈ blockRows := by
  rw [src1727] at hr
  exact chunk27520 (mem_slice rfl hr)

private theorem src1728 : rows1728 = (r027520.drop 26).take 15 := by decide +kernel
theorem actual1728 (r : LabelGraph.Row) (hr : r ∈ rows1728) : r ∈ blockRows := by
  rw [src1728] at hr
  exact chunk27520 (mem_slice rfl hr)

private theorem src1729 : rows1729 = (r027520.drop 41).take 16 := by decide +kernel
theorem actual1729 (r : LabelGraph.Row) (hr : r ∈ rows1729) : r ∈ blockRows := by
  rw [src1729] at hr
  exact chunk27520 (mem_slice rfl hr)

private theorem src1730 : rows1730 = (r027520.drop 57).take 23 := by decide +kernel
theorem actual1730 (r : LabelGraph.Row) (hr : r ∈ rows1730) : r ∈ blockRows := by
  rw [src1730] at hr
  exact chunk27520 (mem_slice rfl hr)

private theorem src1731 : rows1731 = (r027520.drop 80).take 13 := by decide +kernel
theorem actual1731 (r : LabelGraph.Row) (hr : r ∈ rows1731) : r ∈ blockRows := by
  rw [src1731] at hr
  exact chunk27520 (mem_slice rfl hr)

private theorem src1732 : rows1732 = (r027520.drop 93).take 16 := by decide +kernel
theorem actual1732 (r : LabelGraph.Row) (hr : r ∈ rows1732) : r ∈ blockRows := by
  rw [src1732] at hr
  exact chunk27520 (mem_slice rfl hr)

private theorem src1733 : rows1733 = (r027520.drop 109).take 19 ++ (r027648.drop 0).take 4 := by decide +kernel
theorem actual1733 (r : LabelGraph.Row) (hr : r ∈ rows1733) : r ∈ blockRows := by
  rw [src1733] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27520 (mem_slice rfl h)) (fun h => chunk27648 (mem_slice rfl h))

private theorem src1734 : rows1734 = (r027648.drop 4).take 13 := by decide +kernel
theorem actual1734 (r : LabelGraph.Row) (hr : r ∈ rows1734) : r ∈ blockRows := by
  rw [src1734] at hr
  exact chunk27648 (mem_slice rfl hr)

private theorem src1735 : rows1735 = (r027648.drop 17).take 16 := by decide +kernel
theorem actual1735 (r : LabelGraph.Row) (hr : r ∈ rows1735) : r ∈ blockRows := by
  rw [src1735] at hr
  exact chunk27648 (mem_slice rfl hr)

private theorem src1736 : rows1736 = (r027648.drop 33).take 23 := by decide +kernel
theorem actual1736 (r : LabelGraph.Row) (hr : r ∈ rows1736) : r ∈ blockRows := by
  rw [src1736] at hr
  exact chunk27648 (mem_slice rfl hr)

private theorem src1737 : rows1737 = (r027648.drop 56).take 13 := by decide +kernel
theorem actual1737 (r : LabelGraph.Row) (hr : r ∈ rows1737) : r ∈ blockRows := by
  rw [src1737] at hr
  exact chunk27648 (mem_slice rfl hr)

private theorem src1738 : rows1738 = (r027648.drop 69).take 16 := by decide +kernel
theorem actual1738 (r : LabelGraph.Row) (hr : r ∈ rows1738) : r ∈ blockRows := by
  rw [src1738] at hr
  exact chunk27648 (mem_slice rfl hr)

private theorem src1739 : rows1739 = (r027648.drop 85).take 23 := by decide +kernel
theorem actual1739 (r : LabelGraph.Row) (hr : r ∈ rows1739) : r ∈ blockRows := by
  rw [src1739] at hr
  exact chunk27648 (mem_slice rfl hr)

private theorem src1740 : rows1740 = (r027648.drop 108).take 13 := by decide +kernel
theorem actual1740 (r : LabelGraph.Row) (hr : r ∈ rows1740) : r ∈ blockRows := by
  rw [src1740] at hr
  exact chunk27648 (mem_slice rfl hr)

private theorem src1741 : rows1741 = (r027648.drop 121).take 7 ++ (r027776.drop 0).take 7 := by decide +kernel
theorem actual1741 (r : LabelGraph.Row) (hr : r ∈ rows1741) : r ∈ blockRows := by
  rw [src1741] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27648 (mem_slice rfl h)) (fun h => chunk27776 (mem_slice rfl h))

private theorem src1742 : rows1742 = (r027776.drop 7).take 14 := by decide +kernel
theorem actual1742 (r : LabelGraph.Row) (hr : r ∈ rows1742) : r ∈ blockRows := by
  rw [src1742] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1743 : rows1743 = (r027776.drop 21).take 14 := by decide +kernel
theorem actual1743 (r : LabelGraph.Row) (hr : r ∈ rows1743) : r ∈ blockRows := by
  rw [src1743] at hr
  exact chunk27776 (mem_slice rfl hr)

private theorem src1758 : rows1758 = (r027904.drop 99).take 14 := by decide +kernel
theorem actual1758 (r : LabelGraph.Row) (hr : r ∈ rows1758) : r ∈ blockRows := by
  rw [src1758] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1759 : rows1759 = (r027904.drop 113).take 14 := by decide +kernel
theorem actual1759 (r : LabelGraph.Row) (hr : r ∈ rows1759) : r ∈ blockRows := by
  rw [src1759] at hr
  exact chunk27904 (mem_slice rfl hr)

private theorem src1760 : rows1760 = (r027904.drop 127).take 1 ++ (r028032.drop 0).take 13 := by decide +kernel
theorem actual1760 (r : LabelGraph.Row) (hr : r ∈ rows1760) : r ∈ blockRows := by
  rw [src1760] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27904 (mem_slice rfl h)) (fun h => chunk28032 (mem_slice rfl h))

private theorem src1761 : rows1761 = (r028032.drop 13).take 13 := by decide +kernel
theorem actual1761 (r : LabelGraph.Row) (hr : r ∈ rows1761) : r ∈ blockRows := by
  rw [src1761] at hr
  exact chunk28032 (mem_slice rfl hr)

private theorem src1762 : rows1762 = (r028032.drop 26).take 23 := by decide +kernel
theorem actual1762 (r : LabelGraph.Row) (hr : r ∈ rows1762) : r ∈ blockRows := by
  rw [src1762] at hr
  exact chunk28032 (mem_slice rfl hr)

private theorem src1763 : rows1763 = (r028032.drop 49).take 16 := by decide +kernel
theorem actual1763 (r : LabelGraph.Row) (hr : r ∈ rows1763) : r ∈ blockRows := by
  rw [src1763] at hr
  exact chunk28032 (mem_slice rfl hr)

private theorem src1764 : rows1764 = (r028032.drop 65).take 13 := by decide +kernel
theorem actual1764 (r : LabelGraph.Row) (hr : r ∈ rows1764) : r ∈ blockRows := by
  rw [src1764] at hr
  exact chunk28032 (mem_slice rfl hr)

private theorem src1765 : rows1765 = (r028032.drop 78).take 23 := by decide +kernel
theorem actual1765 (r : LabelGraph.Row) (hr : r ∈ rows1765) : r ∈ blockRows := by
  rw [src1765] at hr
  exact chunk28032 (mem_slice rfl hr)

private theorem src1766 : rows1766 = (r028032.drop 101).take 16 := by decide +kernel
theorem actual1766 (r : LabelGraph.Row) (hr : r ∈ rows1766) : r ∈ blockRows := by
  rw [src1766] at hr
  exact chunk28032 (mem_slice rfl hr)

private theorem src1767 : rows1767 = (r028032.drop 117).take 11 ++ (r028160.drop 0).take 2 := by decide +kernel
theorem actual1767 (r : LabelGraph.Row) (hr : r ∈ rows1767) : r ∈ blockRows := by
  rw [src1767] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28032 (mem_slice rfl h)) (fun h => chunk28160 (mem_slice rfl h))

private theorem src1768 : rows1768 = (r028160.drop 2).take 23 := by decide +kernel
theorem actual1768 (r : LabelGraph.Row) (hr : r ∈ rows1768) : r ∈ blockRows := by
  rw [src1768] at hr
  exact chunk28160 (mem_slice rfl hr)

private theorem src1769 : rows1769 = (r028160.drop 25).take 16 := by decide +kernel
theorem actual1769 (r : LabelGraph.Row) (hr : r ∈ rows1769) : r ∈ blockRows := by
  rw [src1769] at hr
  exact chunk28160 (mem_slice rfl hr)

private theorem src1770 : rows1770 = (r028160.drop 41).take 13 := by decide +kernel
theorem actual1770 (r : LabelGraph.Row) (hr : r ∈ rows1770) : r ∈ blockRows := by
  rw [src1770] at hr
  exact chunk28160 (mem_slice rfl hr)

private theorem src1771 : rows1771 = (r028160.drop 54).take 23 := by decide +kernel
theorem actual1771 (r : LabelGraph.Row) (hr : r ∈ rows1771) : r ∈ blockRows := by
  rw [src1771] at hr
  exact chunk28160 (mem_slice rfl hr)

private theorem src1772 : rows1772 = (r028160.drop 77).take 16 := by decide +kernel
theorem actual1772 (r : LabelGraph.Row) (hr : r ∈ rows1772) : r ∈ blockRows := by
  rw [src1772] at hr
  exact chunk28160 (mem_slice rfl hr)

private theorem src1773 : rows1773 = (r028160.drop 93).take 15 := by decide +kernel
theorem actual1773 (r : LabelGraph.Row) (hr : r ∈ rows1773) : r ∈ blockRows := by
  rw [src1773] at hr
  exact chunk28160 (mem_slice rfl hr)

private theorem src1774 : rows1774 = (r028160.drop 108).take 11 := by decide +kernel
theorem actual1774 (r : LabelGraph.Row) (hr : r ∈ rows1774) : r ∈ blockRows := by
  rw [src1774] at hr
  exact chunk28160 (mem_slice rfl hr)

private theorem src1775 : rows1775 = (r028160.drop 119).take 9 ++ (r028288.drop 0).take 5 := by decide +kernel
theorem actual1775 (r : LabelGraph.Row) (hr : r ∈ rows1775) : r ∈ blockRows := by
  rw [src1775] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28160 (mem_slice rfl h)) (fun h => chunk28288 (mem_slice rfl h))

private theorem src1776 : rows1776 = (r028288.drop 5).take 14 := by decide +kernel
theorem actual1776 (r : LabelGraph.Row) (hr : r ∈ rows1776) : r ∈ blockRows := by
  rw [src1776] at hr
  exact chunk28288 (mem_slice rfl hr)

theorem refl1725 : ∀ r ∈ rows1725, ∃ q ∈ rows1776, MirrorRow r q :=
  reflectRow_reached rows1725 rows1776 (by decide +kernel)

theorem refl1726 : ∀ r ∈ rows1726, ∃ q ∈ rows1775, MirrorRow r q :=
  reflectRow_reached rows1726 rows1775 (by decide +kernel)

theorem refl1727 : ∀ r ∈ rows1727, ∃ q ∈ rows1774, MirrorRow r q :=
  reflectRow_reached rows1727 rows1774 (by decide +kernel)

theorem refl1728 : ∀ r ∈ rows1728, ∃ q ∈ rows1773, MirrorRow r q :=
  reflectRow_reached rows1728 rows1773 (by decide +kernel)

theorem refl1729 : ∀ r ∈ rows1729, ∃ q ∈ rows1772, MirrorRow r q :=
  reflectRow_reached rows1729 rows1772 (by decide +kernel)

theorem refl1730 : ∀ r ∈ rows1730, ∃ q ∈ rows1771, MirrorRow r q :=
  reflectRow_reached rows1730 rows1771 (by decide +kernel)

theorem refl1731 : ∀ r ∈ rows1731, ∃ q ∈ rows1770, MirrorRow r q :=
  reflectRow_reached rows1731 rows1770 (by decide +kernel)

theorem refl1732 : ∀ r ∈ rows1732, ∃ q ∈ rows1769, MirrorRow r q :=
  reflectRow_reached rows1732 rows1769 (by decide +kernel)

theorem refl1733 : ∀ r ∈ rows1733, ∃ q ∈ rows1768, MirrorRow r q :=
  reflectRow_reached rows1733 rows1768 (by decide +kernel)

theorem refl1734 : ∀ r ∈ rows1734, ∃ q ∈ rows1767, MirrorRow r q :=
  reflectRow_reached rows1734 rows1767 (by decide +kernel)

theorem refl1735 : ∀ r ∈ rows1735, ∃ q ∈ rows1766, MirrorRow r q :=
  reflectRow_reached rows1735 rows1766 (by decide +kernel)

theorem refl1736 : ∀ r ∈ rows1736, ∃ q ∈ rows1765, MirrorRow r q :=
  reflectRow_reached rows1736 rows1765 (by decide +kernel)

theorem refl1737 : ∀ r ∈ rows1737, ∃ q ∈ rows1764, MirrorRow r q :=
  reflectRow_reached rows1737 rows1764 (by decide +kernel)

theorem refl1738 : ∀ r ∈ rows1738, ∃ q ∈ rows1763, MirrorRow r q :=
  reflectRow_reached rows1738 rows1763 (by decide +kernel)

theorem refl1739 : ∀ r ∈ rows1739, ∃ q ∈ rows1762, MirrorRow r q :=
  reflectRow_reached rows1739 rows1762 (by decide +kernel)

theorem refl1740 : ∀ r ∈ rows1740, ∃ q ∈ rows1761, MirrorRow r q :=
  reflectRow_reached rows1740 rows1761 (by decide +kernel)

theorem refl1741 : ∀ r ∈ rows1741, ∃ q ∈ rows1760, MirrorRow r q :=
  reflectRow_reached rows1741 rows1760 (by decide +kernel)

theorem refl1742 : ∀ r ∈ rows1742, ∃ q ∈ rows1759, MirrorRow r q :=
  reflectRow_reached rows1742 rows1759 (by decide +kernel)

theorem refl1743 : ∀ r ∈ rows1743, ∃ q ∈ rows1758, MirrorRow r q :=
  reflectRow_reached rows1743 rows1758 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1725 : RangePair 1725 1726 :=
  onePair 1725 (pair_covered ret_all_complete scope ranks1725 linked (by decide +kernel) 1725 22 (by decide)
    rows1725 rows1776 actual1725 actual1776 refl1725 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1725))

private theorem pair1726 : RangePair 1726 1727 :=
  onePair 1726 (pair_covered ret_all_complete scope ranks1726 linked (by decide +kernel) 1726 22 (by decide)
    rows1726 rows1775 actual1726 actual1775 refl1726 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1726))

private theorem pair1727 : RangePair 1727 1728 :=
  onePair 1727 (pair_covered ret_all_complete scope ranks1727 linked (by decide +kernel) 1727 22 (by decide)
    rows1727 rows1774 actual1727 actual1774 refl1727 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1727))

private theorem pair1728 : RangePair 1728 1729 :=
  onePair 1728 (pair_covered ret_all_complete scope ranks1728 linked (by decide +kernel) 1728 22 (by decide)
    rows1728 rows1773 actual1728 actual1773 refl1728 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1728))

private theorem pair1729 : RangePair 1729 1730 :=
  onePair 1729 (pair_covered ret_all_complete scope ranks1729 linked (by decide +kernel) 1729 22 (by decide)
    rows1729 rows1772 actual1729 actual1772 refl1729 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1729))

private theorem pair1730 : RangePair 1730 1731 :=
  onePair 1730 (pair_covered ret_all_complete scope ranks1730 linked (by decide +kernel) 1730 22 (by decide)
    rows1730 rows1771 actual1730 actual1771 refl1730 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1730))

private theorem pair1731 : RangePair 1731 1732 :=
  onePair 1731 (pair_covered ret_all_complete scope ranks1731 linked (by decide +kernel) 1731 22 (by decide)
    rows1731 rows1770 actual1731 actual1770 refl1731 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1731))

private theorem pair1732 : RangePair 1732 1733 :=
  onePair 1732 (pair_covered ret_all_complete scope ranks1732 linked (by decide +kernel) 1732 22 (by decide)
    rows1732 rows1769 actual1732 actual1769 refl1732 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1732))

private theorem pair1733 : RangePair 1733 1734 :=
  onePair 1733 (pair_covered ret_all_complete scope ranks1733 linked (by decide +kernel) 1733 22 (by decide)
    rows1733 rows1768 actual1733 actual1768 refl1733 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1733))

private theorem pair1734 : RangePair 1734 1735 :=
  onePair 1734 (pair_covered ret_all_complete scope ranks1734 linked (by decide +kernel) 1734 22 (by decide)
    rows1734 rows1767 actual1734 actual1767 refl1734 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1734))

private theorem pair1735 : RangePair 1735 1736 :=
  onePair 1735 (pair_covered ret_all_complete scope ranks1735 linked (by decide +kernel) 1735 22 (by decide)
    rows1735 rows1766 actual1735 actual1766 refl1735 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1735))

private theorem pair1736 : RangePair 1736 1737 :=
  onePair 1736 (pair_covered ret_all_complete scope ranks1736 linked (by decide +kernel) 1736 22 (by decide)
    rows1736 rows1765 actual1736 actual1765 refl1736 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1736))

private theorem pair1737 : RangePair 1737 1738 :=
  onePair 1737 (pair_covered ret_all_complete scope ranks1737 linked (by decide +kernel) 1737 22 (by decide)
    rows1737 rows1764 actual1737 actual1764 refl1737 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1737))

private theorem pair1738 : RangePair 1738 1739 :=
  onePair 1738 (pair_covered ret_all_complete scope ranks1738 linked (by decide +kernel) 1738 22 (by decide)
    rows1738 rows1763 actual1738 actual1763 refl1738 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1738))

private theorem pair1739 : RangePair 1739 1740 :=
  onePair 1739 (pair_covered ret_all_complete scope ranks1739 linked (by decide +kernel) 1739 22 (by decide)
    rows1739 rows1762 actual1739 actual1762 refl1739 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1739))

private theorem pair1740 : RangePair 1740 1741 :=
  onePair 1740 (pair_covered ret_all_complete scope ranks1740 linked (by decide +kernel) 1740 22 (by decide)
    rows1740 rows1761 actual1740 actual1761 refl1740 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1740))

private theorem pair1741 : RangePair 1741 1742 :=
  onePair 1741 (pair_covered ret_all_complete scope ranks1741 linked (by decide +kernel) 1741 22 (by decide)
    rows1741 rows1760 actual1741 actual1760 refl1741 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1741))

private theorem pair1742 : RangePair 1742 1743 :=
  onePair 1742 (pair_covered ret_all_complete scope ranks1742 linked (by decide +kernel) 1742 22 (by decide)
    rows1742 rows1759 actual1742 actual1759 refl1742 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1742))

private theorem pair1743 : RangePair 1743 1744 :=
  onePair 1743 (pair_covered ret_all_complete scope ranks1743 linked (by decide +kernel) 1743 22 (by decide)
    rows1743 rows1758 actual1743 actual1758 refl1743 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1743))

theorem complete : RangePair 1725 1744 := 
  (joinPair (joinPair (joinPair (joinPair pair1725 pair1726) (joinPair pair1727 pair1728)) (joinPair (joinPair pair1729 pair1730) (joinPair pair1731 (joinPair pair1732 pair1733)))) (joinPair (joinPair (joinPair pair1734 pair1735) (joinPair pair1736 (joinPair pair1737 pair1738))) (joinPair (joinPair pair1739 pair1740) (joinPair pair1741 (joinPair pair1742 pair1743)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1725_1744
