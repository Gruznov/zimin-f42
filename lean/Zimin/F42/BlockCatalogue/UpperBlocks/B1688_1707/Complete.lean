import Zimin.F42.BlockCatalogue.UpperBlocks.B1688_1707.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1688_1707
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk26880 {r : LabelGraph.Row} (h : r ∈ r026880) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk27008 {r : LabelGraph.Row} (h : r ∈ r027008) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk27136 {r : LabelGraph.Row} (h : r ∈ r027136) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28544 {r : LabelGraph.Row} (h : r ∈ r028544) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28672 {r : LabelGraph.Row} (h : r ∈ r028672) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk28800 {r : LabelGraph.Row} (h : r ∈ r028800) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1688 : rows1688 = (r026880.drop 41).take 16 := by decide +kernel
theorem actual1688 (r : LabelGraph.Row) (hr : r ∈ rows1688) : r ∈ blockRows := by
  rw [src1688] at hr
  exact chunk26880 (mem_slice rfl hr)

private theorem src1689 : rows1689 = (r026880.drop 57).take 23 := by decide +kernel
theorem actual1689 (r : LabelGraph.Row) (hr : r ∈ rows1689) : r ∈ blockRows := by
  rw [src1689] at hr
  exact chunk26880 (mem_slice rfl hr)

private theorem src1690 : rows1690 = (r026880.drop 80).take 13 := by decide +kernel
theorem actual1690 (r : LabelGraph.Row) (hr : r ∈ rows1690) : r ∈ blockRows := by
  rw [src1690] at hr
  exact chunk26880 (mem_slice rfl hr)

private theorem src1691 : rows1691 = (r026880.drop 93).take 16 := by decide +kernel
theorem actual1691 (r : LabelGraph.Row) (hr : r ∈ rows1691) : r ∈ blockRows := by
  rw [src1691] at hr
  exact chunk26880 (mem_slice rfl hr)

private theorem src1692 : rows1692 = (r026880.drop 109).take 19 ++ (r027008.drop 0).take 4 := by decide +kernel
theorem actual1692 (r : LabelGraph.Row) (hr : r ∈ rows1692) : r ∈ blockRows := by
  rw [src1692] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk26880 (mem_slice rfl h)) (fun h => chunk27008 (mem_slice rfl h))

private theorem src1693 : rows1693 = (r027008.drop 4).take 13 := by decide +kernel
theorem actual1693 (r : LabelGraph.Row) (hr : r ∈ rows1693) : r ∈ blockRows := by
  rw [src1693] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1694 : rows1694 = (r027008.drop 17).take 16 := by decide +kernel
theorem actual1694 (r : LabelGraph.Row) (hr : r ∈ rows1694) : r ∈ blockRows := by
  rw [src1694] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1695 : rows1695 = (r027008.drop 33).take 23 := by decide +kernel
theorem actual1695 (r : LabelGraph.Row) (hr : r ∈ rows1695) : r ∈ blockRows := by
  rw [src1695] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1696 : rows1696 = (r027008.drop 56).take 13 := by decide +kernel
theorem actual1696 (r : LabelGraph.Row) (hr : r ∈ rows1696) : r ∈ blockRows := by
  rw [src1696] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1697 : rows1697 = (r027008.drop 69).take 14 := by decide +kernel
theorem actual1697 (r : LabelGraph.Row) (hr : r ∈ rows1697) : r ∈ blockRows := by
  rw [src1697] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1698 : rows1698 = (r027008.drop 83).take 14 := by decide +kernel
theorem actual1698 (r : LabelGraph.Row) (hr : r ∈ rows1698) : r ∈ blockRows := by
  rw [src1698] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1699 : rows1699 = (r027008.drop 97).take 14 := by decide +kernel
theorem actual1699 (r : LabelGraph.Row) (hr : r ∈ rows1699) : r ∈ blockRows := by
  rw [src1699] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1700 : rows1700 = (r027008.drop 111).take 14 := by decide +kernel
theorem actual1700 (r : LabelGraph.Row) (hr : r ∈ rows1700) : r ∈ blockRows := by
  rw [src1700] at hr
  exact chunk27008 (mem_slice rfl hr)

private theorem src1701 : rows1701 = (r027008.drop 125).take 3 ++ (r027136.drop 0).take 11 := by decide +kernel
theorem actual1701 (r : LabelGraph.Row) (hr : r ∈ rows1701) : r ∈ blockRows := by
  rw [src1701] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk27008 (mem_slice rfl h)) (fun h => chunk27136 (mem_slice rfl h))

private theorem src1702 : rows1702 = (r027136.drop 11).take 14 := by decide +kernel
theorem actual1702 (r : LabelGraph.Row) (hr : r ∈ rows1702) : r ∈ blockRows := by
  rw [src1702] at hr
  exact chunk27136 (mem_slice rfl hr)

private theorem src1703 : rows1703 = (r027136.drop 25).take 14 := by decide +kernel
theorem actual1703 (r : LabelGraph.Row) (hr : r ∈ rows1703) : r ∈ blockRows := by
  rw [src1703] at hr
  exact chunk27136 (mem_slice rfl hr)

private theorem src1704 : rows1704 = (r027136.drop 39).take 14 := by decide +kernel
theorem actual1704 (r : LabelGraph.Row) (hr : r ∈ rows1704) : r ∈ blockRows := by
  rw [src1704] at hr
  exact chunk27136 (mem_slice rfl hr)

private theorem src1705 : rows1705 = (r027136.drop 53).take 11 := by decide +kernel
theorem actual1705 (r : LabelGraph.Row) (hr : r ∈ rows1705) : r ∈ blockRows := by
  rw [src1705] at hr
  exact chunk27136 (mem_slice rfl hr)

private theorem src1706 : rows1706 = (r027136.drop 64).take 15 := by decide +kernel
theorem actual1706 (r : LabelGraph.Row) (hr : r ∈ rows1706) : r ∈ blockRows := by
  rw [src1706] at hr
  exact chunk27136 (mem_slice rfl hr)

private theorem src1795 : rows1795 = (r028544.drop 55).take 15 := by decide +kernel
theorem actual1795 (r : LabelGraph.Row) (hr : r ∈ rows1795) : r ∈ blockRows := by
  rw [src1795] at hr
  exact chunk28544 (mem_slice rfl hr)

private theorem src1796 : rows1796 = (r028544.drop 70).take 11 := by decide +kernel
theorem actual1796 (r : LabelGraph.Row) (hr : r ∈ rows1796) : r ∈ blockRows := by
  rw [src1796] at hr
  exact chunk28544 (mem_slice rfl hr)

private theorem src1797 : rows1797 = (r028544.drop 81).take 14 := by decide +kernel
theorem actual1797 (r : LabelGraph.Row) (hr : r ∈ rows1797) : r ∈ blockRows := by
  rw [src1797] at hr
  exact chunk28544 (mem_slice rfl hr)

private theorem src1798 : rows1798 = (r028544.drop 95).take 14 := by decide +kernel
theorem actual1798 (r : LabelGraph.Row) (hr : r ∈ rows1798) : r ∈ blockRows := by
  rw [src1798] at hr
  exact chunk28544 (mem_slice rfl hr)

private theorem src1799 : rows1799 = (r028544.drop 109).take 14 := by decide +kernel
theorem actual1799 (r : LabelGraph.Row) (hr : r ∈ rows1799) : r ∈ blockRows := by
  rw [src1799] at hr
  exact chunk28544 (mem_slice rfl hr)

private theorem src1800 : rows1800 = (r028544.drop 123).take 5 ++ (r028672.drop 0).take 9 := by decide +kernel
theorem actual1800 (r : LabelGraph.Row) (hr : r ∈ rows1800) : r ∈ blockRows := by
  rw [src1800] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28544 (mem_slice rfl h)) (fun h => chunk28672 (mem_slice rfl h))

private theorem src1801 : rows1801 = (r028672.drop 9).take 14 := by decide +kernel
theorem actual1801 (r : LabelGraph.Row) (hr : r ∈ rows1801) : r ∈ blockRows := by
  rw [src1801] at hr
  exact chunk28672 (mem_slice rfl hr)

private theorem src1802 : rows1802 = (r028672.drop 23).take 14 := by decide +kernel
theorem actual1802 (r : LabelGraph.Row) (hr : r ∈ rows1802) : r ∈ blockRows := by
  rw [src1802] at hr
  exact chunk28672 (mem_slice rfl hr)

private theorem src1803 : rows1803 = (r028672.drop 37).take 14 := by decide +kernel
theorem actual1803 (r : LabelGraph.Row) (hr : r ∈ rows1803) : r ∈ blockRows := by
  rw [src1803] at hr
  exact chunk28672 (mem_slice rfl hr)

private theorem src1804 : rows1804 = (r028672.drop 51).take 14 := by decide +kernel
theorem actual1804 (r : LabelGraph.Row) (hr : r ∈ rows1804) : r ∈ blockRows := by
  rw [src1804] at hr
  exact chunk28672 (mem_slice rfl hr)

private theorem src1805 : rows1805 = (r028672.drop 65).take 13 := by decide +kernel
theorem actual1805 (r : LabelGraph.Row) (hr : r ∈ rows1805) : r ∈ blockRows := by
  rw [src1805] at hr
  exact chunk28672 (mem_slice rfl hr)

private theorem src1806 : rows1806 = (r028672.drop 78).take 23 := by decide +kernel
theorem actual1806 (r : LabelGraph.Row) (hr : r ∈ rows1806) : r ∈ blockRows := by
  rw [src1806] at hr
  exact chunk28672 (mem_slice rfl hr)

private theorem src1807 : rows1807 = (r028672.drop 101).take 16 := by decide +kernel
theorem actual1807 (r : LabelGraph.Row) (hr : r ∈ rows1807) : r ∈ blockRows := by
  rw [src1807] at hr
  exact chunk28672 (mem_slice rfl hr)

private theorem src1808 : rows1808 = (r028672.drop 117).take 11 ++ (r028800.drop 0).take 2 := by decide +kernel
theorem actual1808 (r : LabelGraph.Row) (hr : r ∈ rows1808) : r ∈ blockRows := by
  rw [src1808] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28672 (mem_slice rfl h)) (fun h => chunk28800 (mem_slice rfl h))

private theorem src1809 : rows1809 = (r028800.drop 2).take 23 := by decide +kernel
theorem actual1809 (r : LabelGraph.Row) (hr : r ∈ rows1809) : r ∈ blockRows := by
  rw [src1809] at hr
  exact chunk28800 (mem_slice rfl hr)

private theorem src1810 : rows1810 = (r028800.drop 25).take 16 := by decide +kernel
theorem actual1810 (r : LabelGraph.Row) (hr : r ∈ rows1810) : r ∈ blockRows := by
  rw [src1810] at hr
  exact chunk28800 (mem_slice rfl hr)

private theorem src1811 : rows1811 = (r028800.drop 41).take 13 := by decide +kernel
theorem actual1811 (r : LabelGraph.Row) (hr : r ∈ rows1811) : r ∈ blockRows := by
  rw [src1811] at hr
  exact chunk28800 (mem_slice rfl hr)

private theorem src1812 : rows1812 = (r028800.drop 54).take 23 := by decide +kernel
theorem actual1812 (r : LabelGraph.Row) (hr : r ∈ rows1812) : r ∈ blockRows := by
  rw [src1812] at hr
  exact chunk28800 (mem_slice rfl hr)

private theorem src1813 : rows1813 = (r028800.drop 77).take 16 := by decide +kernel
theorem actual1813 (r : LabelGraph.Row) (hr : r ∈ rows1813) : r ∈ blockRows := by
  rw [src1813] at hr
  exact chunk28800 (mem_slice rfl hr)

theorem refl1688 : ∀ r ∈ rows1688, ∃ q ∈ rows1813, MirrorRow r q :=
  reflectRow_reached rows1688 rows1813 (by decide +kernel)

theorem refl1689 : ∀ r ∈ rows1689, ∃ q ∈ rows1812, MirrorRow r q :=
  reflectRow_reached rows1689 rows1812 (by decide +kernel)

theorem refl1690 : ∀ r ∈ rows1690, ∃ q ∈ rows1811, MirrorRow r q :=
  reflectRow_reached rows1690 rows1811 (by decide +kernel)

theorem refl1691 : ∀ r ∈ rows1691, ∃ q ∈ rows1810, MirrorRow r q :=
  reflectRow_reached rows1691 rows1810 (by decide +kernel)

theorem refl1692 : ∀ r ∈ rows1692, ∃ q ∈ rows1809, MirrorRow r q :=
  reflectRow_reached rows1692 rows1809 (by decide +kernel)

theorem refl1693 : ∀ r ∈ rows1693, ∃ q ∈ rows1808, MirrorRow r q :=
  reflectRow_reached rows1693 rows1808 (by decide +kernel)

theorem refl1694 : ∀ r ∈ rows1694, ∃ q ∈ rows1807, MirrorRow r q :=
  reflectRow_reached rows1694 rows1807 (by decide +kernel)

theorem refl1695 : ∀ r ∈ rows1695, ∃ q ∈ rows1806, MirrorRow r q :=
  reflectRow_reached rows1695 rows1806 (by decide +kernel)

theorem refl1696 : ∀ r ∈ rows1696, ∃ q ∈ rows1805, MirrorRow r q :=
  reflectRow_reached rows1696 rows1805 (by decide +kernel)

theorem refl1697 : ∀ r ∈ rows1697, ∃ q ∈ rows1804, MirrorRow r q :=
  reflectRow_reached rows1697 rows1804 (by decide +kernel)

theorem refl1698 : ∀ r ∈ rows1698, ∃ q ∈ rows1803, MirrorRow r q :=
  reflectRow_reached rows1698 rows1803 (by decide +kernel)

theorem refl1699 : ∀ r ∈ rows1699, ∃ q ∈ rows1802, MirrorRow r q :=
  reflectRow_reached rows1699 rows1802 (by decide +kernel)

theorem refl1700 : ∀ r ∈ rows1700, ∃ q ∈ rows1801, MirrorRow r q :=
  reflectRow_reached rows1700 rows1801 (by decide +kernel)

theorem refl1701 : ∀ r ∈ rows1701, ∃ q ∈ rows1800, MirrorRow r q :=
  reflectRow_reached rows1701 rows1800 (by decide +kernel)

theorem refl1702 : ∀ r ∈ rows1702, ∃ q ∈ rows1799, MirrorRow r q :=
  reflectRow_reached rows1702 rows1799 (by decide +kernel)

theorem refl1703 : ∀ r ∈ rows1703, ∃ q ∈ rows1798, MirrorRow r q :=
  reflectRow_reached rows1703 rows1798 (by decide +kernel)

theorem refl1704 : ∀ r ∈ rows1704, ∃ q ∈ rows1797, MirrorRow r q :=
  reflectRow_reached rows1704 rows1797 (by decide +kernel)

theorem refl1705 : ∀ r ∈ rows1705, ∃ q ∈ rows1796, MirrorRow r q :=
  reflectRow_reached rows1705 rows1796 (by decide +kernel)

theorem refl1706 : ∀ r ∈ rows1706, ∃ q ∈ rows1795, MirrorRow r q :=
  reflectRow_reached rows1706 rows1795 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1688 : RangePair 1688 1689 :=
  onePair 1688 (pair_covered ret_all_complete scope ranks1688 linked (by decide +kernel) 1688 22 (by decide)
    rows1688 rows1813 actual1688 actual1813 refl1688 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1688))

private theorem pair1689 : RangePair 1689 1690 :=
  onePair 1689 (pair_covered ret_all_complete scope ranks1689 linked (by decide +kernel) 1689 22 (by decide)
    rows1689 rows1812 actual1689 actual1812 refl1689 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1689))

private theorem pair1690 : RangePair 1690 1691 :=
  onePair 1690 (pair_covered ret_all_complete scope ranks1690 linked (by decide +kernel) 1690 22 (by decide)
    rows1690 rows1811 actual1690 actual1811 refl1690 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1690))

private theorem pair1691 : RangePair 1691 1692 :=
  onePair 1691 (pair_covered ret_all_complete scope ranks1691 linked (by decide +kernel) 1691 22 (by decide)
    rows1691 rows1810 actual1691 actual1810 refl1691 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1691))

private theorem pair1692 : RangePair 1692 1693 :=
  onePair 1692 (pair_covered ret_all_complete scope ranks1692 linked (by decide +kernel) 1692 22 (by decide)
    rows1692 rows1809 actual1692 actual1809 refl1692 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1692))

private theorem pair1693 : RangePair 1693 1694 :=
  onePair 1693 (pair_covered ret_all_complete scope ranks1693 linked (by decide +kernel) 1693 22 (by decide)
    rows1693 rows1808 actual1693 actual1808 refl1693 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1693))

private theorem pair1694 : RangePair 1694 1695 :=
  onePair 1694 (pair_covered ret_all_complete scope ranks1694 linked (by decide +kernel) 1694 22 (by decide)
    rows1694 rows1807 actual1694 actual1807 refl1694 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1694))

private theorem pair1695 : RangePair 1695 1696 :=
  onePair 1695 (pair_covered ret_all_complete scope ranks1695 linked (by decide +kernel) 1695 22 (by decide)
    rows1695 rows1806 actual1695 actual1806 refl1695 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1695))

private theorem pair1696 : RangePair 1696 1697 :=
  onePair 1696 (pair_covered ret_all_complete scope ranks1696 linked (by decide +kernel) 1696 22 (by decide)
    rows1696 rows1805 actual1696 actual1805 refl1696 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1696))

private theorem pair1697 : RangePair 1697 1698 :=
  onePair 1697 (pair_covered ret_all_complete scope ranks1697 linked (by decide +kernel) 1697 22 (by decide)
    rows1697 rows1804 actual1697 actual1804 refl1697 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1697))

private theorem pair1698 : RangePair 1698 1699 :=
  onePair 1698 (pair_covered ret_all_complete scope ranks1698 linked (by decide +kernel) 1698 22 (by decide)
    rows1698 rows1803 actual1698 actual1803 refl1698 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1698))

private theorem pair1699 : RangePair 1699 1700 :=
  onePair 1699 (pair_covered ret_all_complete scope ranks1699 linked (by decide +kernel) 1699 22 (by decide)
    rows1699 rows1802 actual1699 actual1802 refl1699 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1699))

private theorem pair1700 : RangePair 1700 1701 :=
  onePair 1700 (pair_covered ret_all_complete scope ranks1700 linked (by decide +kernel) 1700 22 (by decide)
    rows1700 rows1801 actual1700 actual1801 refl1700 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1700))

private theorem pair1701 : RangePair 1701 1702 :=
  onePair 1701 (pair_covered ret_all_complete scope ranks1701 linked (by decide +kernel) 1701 22 (by decide)
    rows1701 rows1800 actual1701 actual1800 refl1701 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1701))

private theorem pair1702 : RangePair 1702 1703 :=
  onePair 1702 (pair_covered ret_all_complete scope ranks1702 linked (by decide +kernel) 1702 22 (by decide)
    rows1702 rows1799 actual1702 actual1799 refl1702 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1702))

private theorem pair1703 : RangePair 1703 1704 :=
  onePair 1703 (pair_covered ret_all_complete scope ranks1703 linked (by decide +kernel) 1703 22 (by decide)
    rows1703 rows1798 actual1703 actual1798 refl1703 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1703))

private theorem pair1704 : RangePair 1704 1705 :=
  onePair 1704 (pair_covered ret_all_complete scope ranks1704 linked (by decide +kernel) 1704 22 (by decide)
    rows1704 rows1797 actual1704 actual1797 refl1704 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1704))

private theorem pair1705 : RangePair 1705 1706 :=
  onePair 1705 (pair_covered ret_all_complete scope ranks1705 linked (by decide +kernel) 1705 22 (by decide)
    rows1705 rows1796 actual1705 actual1796 refl1705 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1705))

private theorem pair1706 : RangePair 1706 1707 :=
  onePair 1706 (pair_covered ret_all_complete scope ranks1706 linked (by decide +kernel) 1706 22 (by decide)
    rows1706 rows1795 actual1706 actual1795 refl1706 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1706))

theorem complete : RangePair 1688 1707 := 
  (joinPair (joinPair (joinPair (joinPair pair1688 pair1689) (joinPair pair1690 pair1691)) (joinPair (joinPair pair1692 pair1693) (joinPair pair1694 (joinPair pair1695 pair1696)))) (joinPair (joinPair (joinPair pair1697 pair1698) (joinPair pair1699 (joinPair pair1700 pair1701))) (joinPair (joinPair pair1702 pair1703) (joinPair pair1704 (joinPair pair1705 pair1706)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1688_1707
