import Zimin.F42.BlockCatalogue.UpperBlocks.B1668_1688.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1668_1688
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk26496 {r : LabelGraph.Row} (h : r ∈ r026496) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk26624 {r : LabelGraph.Row} (h : r ∈ r026624) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk26752 {r : LabelGraph.Row} (h : r ∈ r026752) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk26880 {r : LabelGraph.Row} (h : r ∈ r026880) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk28800 {r : LabelGraph.Row} (h : r ∈ r028800) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk28928 {r : LabelGraph.Row} (h : r ∈ r028928) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk29056 {r : LabelGraph.Row} (h : r ∈ r029056) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk29184 {r : LabelGraph.Row} (h : r ∈ r029184) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1668 : rows1668 = (r026496.drop 118).take 10 ++ (r026624.drop 0).take 3 := by decide +kernel
theorem actual1668 (r : LabelGraph.Row) (hr : r ∈ rows1668) : r ∈ blockRows := by
  rw [src1668] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk26496 (mem_slice rfl h)) (fun h => chunk26624 (mem_slice rfl h))

private theorem src1669 : rows1669 = (r026624.drop 3).take 16 := by decide +kernel
theorem actual1669 (r : LabelGraph.Row) (hr : r ∈ rows1669) : r ∈ blockRows := by
  rw [src1669] at hr
  exact chunk26624 (mem_slice rfl hr)

private theorem src1670 : rows1670 = (r026624.drop 19).take 23 := by decide +kernel
theorem actual1670 (r : LabelGraph.Row) (hr : r ∈ rows1670) : r ∈ blockRows := by
  rw [src1670] at hr
  exact chunk26624 (mem_slice rfl hr)

private theorem src1671 : rows1671 = (r026624.drop 42).take 13 := by decide +kernel
theorem actual1671 (r : LabelGraph.Row) (hr : r ∈ rows1671) : r ∈ blockRows := by
  rw [src1671] at hr
  exact chunk26624 (mem_slice rfl hr)

private theorem src1672 : rows1672 = (r026624.drop 55).take 16 := by decide +kernel
theorem actual1672 (r : LabelGraph.Row) (hr : r ∈ rows1672) : r ∈ blockRows := by
  rw [src1672] at hr
  exact chunk26624 (mem_slice rfl hr)

private theorem src1673 : rows1673 = (r026624.drop 71).take 23 := by decide +kernel
theorem actual1673 (r : LabelGraph.Row) (hr : r ∈ rows1673) : r ∈ blockRows := by
  rw [src1673] at hr
  exact chunk26624 (mem_slice rfl hr)

private theorem src1674 : rows1674 = (r026624.drop 94).take 13 := by decide +kernel
theorem actual1674 (r : LabelGraph.Row) (hr : r ∈ rows1674) : r ∈ blockRows := by
  rw [src1674] at hr
  exact chunk26624 (mem_slice rfl hr)

private theorem src1675 : rows1675 = (r026624.drop 107).take 14 := by decide +kernel
theorem actual1675 (r : LabelGraph.Row) (hr : r ∈ rows1675) : r ∈ blockRows := by
  rw [src1675] at hr
  exact chunk26624 (mem_slice rfl hr)

private theorem src1676 : rows1676 = (r026624.drop 121).take 7 ++ (r026752.drop 0).take 7 := by decide +kernel
theorem actual1676 (r : LabelGraph.Row) (hr : r ∈ rows1676) : r ∈ blockRows := by
  rw [src1676] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk26624 (mem_slice rfl h)) (fun h => chunk26752 (mem_slice rfl h))

private theorem src1677 : rows1677 = (r026752.drop 7).take 14 := by decide +kernel
theorem actual1677 (r : LabelGraph.Row) (hr : r ∈ rows1677) : r ∈ blockRows := by
  rw [src1677] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1678 : rows1678 = (r026752.drop 21).take 14 := by decide +kernel
theorem actual1678 (r : LabelGraph.Row) (hr : r ∈ rows1678) : r ∈ blockRows := by
  rw [src1678] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1679 : rows1679 = (r026752.drop 35).take 14 := by decide +kernel
theorem actual1679 (r : LabelGraph.Row) (hr : r ∈ rows1679) : r ∈ blockRows := by
  rw [src1679] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1680 : rows1680 = (r026752.drop 49).take 14 := by decide +kernel
theorem actual1680 (r : LabelGraph.Row) (hr : r ∈ rows1680) : r ∈ blockRows := by
  rw [src1680] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1681 : rows1681 = (r026752.drop 63).take 14 := by decide +kernel
theorem actual1681 (r : LabelGraph.Row) (hr : r ∈ rows1681) : r ∈ blockRows := by
  rw [src1681] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1682 : rows1682 = (r026752.drop 77).take 14 := by decide +kernel
theorem actual1682 (r : LabelGraph.Row) (hr : r ∈ rows1682) : r ∈ blockRows := by
  rw [src1682] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1683 : rows1683 = (r026752.drop 91).take 11 := by decide +kernel
theorem actual1683 (r : LabelGraph.Row) (hr : r ∈ rows1683) : r ∈ blockRows := by
  rw [src1683] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1684 : rows1684 = (r026752.drop 102).take 15 := by decide +kernel
theorem actual1684 (r : LabelGraph.Row) (hr : r ∈ rows1684) : r ∈ blockRows := by
  rw [src1684] at hr
  exact chunk26752 (mem_slice rfl hr)

private theorem src1685 : rows1685 = (r026752.drop 117).take 11 ++ (r026880.drop 0).take 5 := by decide +kernel
theorem actual1685 (r : LabelGraph.Row) (hr : r ∈ rows1685) : r ∈ blockRows := by
  rw [src1685] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk26752 (mem_slice rfl h)) (fun h => chunk26880 (mem_slice rfl h))

private theorem src1686 : rows1686 = (r026880.drop 5).take 23 := by decide +kernel
theorem actual1686 (r : LabelGraph.Row) (hr : r ∈ rows1686) : r ∈ blockRows := by
  rw [src1686] at hr
  exact chunk26880 (mem_slice rfl hr)

private theorem src1687 : rows1687 = (r026880.drop 28).take 13 := by decide +kernel
theorem actual1687 (r : LabelGraph.Row) (hr : r ∈ rows1687) : r ∈ blockRows := by
  rw [src1687] at hr
  exact chunk26880 (mem_slice rfl hr)

private theorem src1814 : rows1814 = (r028800.drop 93).take 13 := by decide +kernel
theorem actual1814 (r : LabelGraph.Row) (hr : r ∈ rows1814) : r ∈ blockRows := by
  rw [src1814] at hr
  exact chunk28800 (mem_slice rfl hr)

private theorem src1815 : rows1815 = (r028800.drop 106).take 22 ++ (r028928.drop 0).take 1 := by decide +kernel
theorem actual1815 (r : LabelGraph.Row) (hr : r ∈ rows1815) : r ∈ blockRows := by
  rw [src1815] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28800 (mem_slice rfl h)) (fun h => chunk28928 (mem_slice rfl h))

private theorem src1816 : rows1816 = (r028928.drop 1).take 16 := by decide +kernel
theorem actual1816 (r : LabelGraph.Row) (hr : r ∈ rows1816) : r ∈ blockRows := by
  rw [src1816] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1817 : rows1817 = (r028928.drop 17).take 15 := by decide +kernel
theorem actual1817 (r : LabelGraph.Row) (hr : r ∈ rows1817) : r ∈ blockRows := by
  rw [src1817] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1818 : rows1818 = (r028928.drop 32).take 11 := by decide +kernel
theorem actual1818 (r : LabelGraph.Row) (hr : r ∈ rows1818) : r ∈ blockRows := by
  rw [src1818] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1819 : rows1819 = (r028928.drop 43).take 14 := by decide +kernel
theorem actual1819 (r : LabelGraph.Row) (hr : r ∈ rows1819) : r ∈ blockRows := by
  rw [src1819] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1820 : rows1820 = (r028928.drop 57).take 14 := by decide +kernel
theorem actual1820 (r : LabelGraph.Row) (hr : r ∈ rows1820) : r ∈ blockRows := by
  rw [src1820] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1821 : rows1821 = (r028928.drop 71).take 14 := by decide +kernel
theorem actual1821 (r : LabelGraph.Row) (hr : r ∈ rows1821) : r ∈ blockRows := by
  rw [src1821] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1822 : rows1822 = (r028928.drop 85).take 14 := by decide +kernel
theorem actual1822 (r : LabelGraph.Row) (hr : r ∈ rows1822) : r ∈ blockRows := by
  rw [src1822] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1823 : rows1823 = (r028928.drop 99).take 14 := by decide +kernel
theorem actual1823 (r : LabelGraph.Row) (hr : r ∈ rows1823) : r ∈ blockRows := by
  rw [src1823] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1824 : rows1824 = (r028928.drop 113).take 14 := by decide +kernel
theorem actual1824 (r : LabelGraph.Row) (hr : r ∈ rows1824) : r ∈ blockRows := by
  rw [src1824] at hr
  exact chunk28928 (mem_slice rfl hr)

private theorem src1825 : rows1825 = (r028928.drop 127).take 1 ++ (r029056.drop 0).take 13 := by decide +kernel
theorem actual1825 (r : LabelGraph.Row) (hr : r ∈ rows1825) : r ∈ blockRows := by
  rw [src1825] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk28928 (mem_slice rfl h)) (fun h => chunk29056 (mem_slice rfl h))

private theorem src1826 : rows1826 = (r029056.drop 13).take 14 := by decide +kernel
theorem actual1826 (r : LabelGraph.Row) (hr : r ∈ rows1826) : r ∈ blockRows := by
  rw [src1826] at hr
  exact chunk29056 (mem_slice rfl hr)

private theorem src1827 : rows1827 = (r029056.drop 27).take 13 := by decide +kernel
theorem actual1827 (r : LabelGraph.Row) (hr : r ∈ rows1827) : r ∈ blockRows := by
  rw [src1827] at hr
  exact chunk29056 (mem_slice rfl hr)

private theorem src1828 : rows1828 = (r029056.drop 40).take 23 := by decide +kernel
theorem actual1828 (r : LabelGraph.Row) (hr : r ∈ rows1828) : r ∈ blockRows := by
  rw [src1828] at hr
  exact chunk29056 (mem_slice rfl hr)

private theorem src1829 : rows1829 = (r029056.drop 63).take 16 := by decide +kernel
theorem actual1829 (r : LabelGraph.Row) (hr : r ∈ rows1829) : r ∈ blockRows := by
  rw [src1829] at hr
  exact chunk29056 (mem_slice rfl hr)

private theorem src1830 : rows1830 = (r029056.drop 79).take 13 := by decide +kernel
theorem actual1830 (r : LabelGraph.Row) (hr : r ∈ rows1830) : r ∈ blockRows := by
  rw [src1830] at hr
  exact chunk29056 (mem_slice rfl hr)

private theorem src1831 : rows1831 = (r029056.drop 92).take 23 := by decide +kernel
theorem actual1831 (r : LabelGraph.Row) (hr : r ∈ rows1831) : r ∈ blockRows := by
  rw [src1831] at hr
  exact chunk29056 (mem_slice rfl hr)

private theorem src1832 : rows1832 = (r029056.drop 115).take 13 ++ (r029184.drop 0).take 3 := by decide +kernel
theorem actual1832 (r : LabelGraph.Row) (hr : r ∈ rows1832) : r ∈ blockRows := by
  rw [src1832] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk29056 (mem_slice rfl h)) (fun h => chunk29184 (mem_slice rfl h))

private theorem src1833 : rows1833 = (r029184.drop 3).take 13 := by decide +kernel
theorem actual1833 (r : LabelGraph.Row) (hr : r ∈ rows1833) : r ∈ blockRows := by
  rw [src1833] at hr
  exact chunk29184 (mem_slice rfl hr)

theorem refl1668 : ∀ r ∈ rows1668, ∃ q ∈ rows1833, MirrorRow r q :=
  reflectRow_reached rows1668 rows1833 (by decide +kernel)

theorem refl1669 : ∀ r ∈ rows1669, ∃ q ∈ rows1832, MirrorRow r q :=
  reflectRow_reached rows1669 rows1832 (by decide +kernel)

theorem refl1670 : ∀ r ∈ rows1670, ∃ q ∈ rows1831, MirrorRow r q :=
  reflectRow_reached rows1670 rows1831 (by decide +kernel)

theorem refl1671 : ∀ r ∈ rows1671, ∃ q ∈ rows1830, MirrorRow r q :=
  reflectRow_reached rows1671 rows1830 (by decide +kernel)

theorem refl1672 : ∀ r ∈ rows1672, ∃ q ∈ rows1829, MirrorRow r q :=
  reflectRow_reached rows1672 rows1829 (by decide +kernel)

theorem refl1673 : ∀ r ∈ rows1673, ∃ q ∈ rows1828, MirrorRow r q :=
  reflectRow_reached rows1673 rows1828 (by decide +kernel)

theorem refl1674 : ∀ r ∈ rows1674, ∃ q ∈ rows1827, MirrorRow r q :=
  reflectRow_reached rows1674 rows1827 (by decide +kernel)

theorem refl1675 : ∀ r ∈ rows1675, ∃ q ∈ rows1826, MirrorRow r q :=
  reflectRow_reached rows1675 rows1826 (by decide +kernel)

theorem refl1676 : ∀ r ∈ rows1676, ∃ q ∈ rows1825, MirrorRow r q :=
  reflectRow_reached rows1676 rows1825 (by decide +kernel)

theorem refl1677 : ∀ r ∈ rows1677, ∃ q ∈ rows1824, MirrorRow r q :=
  reflectRow_reached rows1677 rows1824 (by decide +kernel)

theorem refl1678 : ∀ r ∈ rows1678, ∃ q ∈ rows1823, MirrorRow r q :=
  reflectRow_reached rows1678 rows1823 (by decide +kernel)

theorem refl1679 : ∀ r ∈ rows1679, ∃ q ∈ rows1822, MirrorRow r q :=
  reflectRow_reached rows1679 rows1822 (by decide +kernel)

theorem refl1680 : ∀ r ∈ rows1680, ∃ q ∈ rows1821, MirrorRow r q :=
  reflectRow_reached rows1680 rows1821 (by decide +kernel)

theorem refl1681 : ∀ r ∈ rows1681, ∃ q ∈ rows1820, MirrorRow r q :=
  reflectRow_reached rows1681 rows1820 (by decide +kernel)

theorem refl1682 : ∀ r ∈ rows1682, ∃ q ∈ rows1819, MirrorRow r q :=
  reflectRow_reached rows1682 rows1819 (by decide +kernel)

theorem refl1683 : ∀ r ∈ rows1683, ∃ q ∈ rows1818, MirrorRow r q :=
  reflectRow_reached rows1683 rows1818 (by decide +kernel)

theorem refl1684 : ∀ r ∈ rows1684, ∃ q ∈ rows1817, MirrorRow r q :=
  reflectRow_reached rows1684 rows1817 (by decide +kernel)

theorem refl1685 : ∀ r ∈ rows1685, ∃ q ∈ rows1816, MirrorRow r q :=
  reflectRow_reached rows1685 rows1816 (by decide +kernel)

theorem refl1686 : ∀ r ∈ rows1686, ∃ q ∈ rows1815, MirrorRow r q :=
  reflectRow_reached rows1686 rows1815 (by decide +kernel)

theorem refl1687 : ∀ r ∈ rows1687, ∃ q ∈ rows1814, MirrorRow r q :=
  reflectRow_reached rows1687 rows1814 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1668 : RangePair 1668 1669 :=
  onePair 1668 (pair_covered ret_all_complete scope ranks1668 linked (by decide +kernel) 1668 22 (by decide)
    rows1668 rows1833 actual1668 actual1833 refl1668 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1668))

private theorem pair1669 : RangePair 1669 1670 :=
  onePair 1669 (pair_covered ret_all_complete scope ranks1669 linked (by decide +kernel) 1669 22 (by decide)
    rows1669 rows1832 actual1669 actual1832 refl1669 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1669))

private theorem pair1670 : RangePair 1670 1671 :=
  onePair 1670 (pair_covered ret_all_complete scope ranks1670 linked (by decide +kernel) 1670 22 (by decide)
    rows1670 rows1831 actual1670 actual1831 refl1670 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1670))

private theorem pair1671 : RangePair 1671 1672 :=
  onePair 1671 (pair_covered ret_all_complete scope ranks1671 linked (by decide +kernel) 1671 22 (by decide)
    rows1671 rows1830 actual1671 actual1830 refl1671 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1671))

private theorem pair1672 : RangePair 1672 1673 :=
  onePair 1672 (pair_covered ret_all_complete scope ranks1672 linked (by decide +kernel) 1672 22 (by decide)
    rows1672 rows1829 actual1672 actual1829 refl1672 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1672))

private theorem pair1673 : RangePair 1673 1674 :=
  onePair 1673 (pair_covered ret_all_complete scope ranks1673 linked (by decide +kernel) 1673 22 (by decide)
    rows1673 rows1828 actual1673 actual1828 refl1673 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1673))

private theorem pair1674 : RangePair 1674 1675 :=
  onePair 1674 (pair_covered ret_all_complete scope ranks1674 linked (by decide +kernel) 1674 22 (by decide)
    rows1674 rows1827 actual1674 actual1827 refl1674 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1674))

private theorem pair1675 : RangePair 1675 1676 :=
  onePair 1675 (pair_covered ret_all_complete scope ranks1675 linked (by decide +kernel) 1675 22 (by decide)
    rows1675 rows1826 actual1675 actual1826 refl1675 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1675))

private theorem pair1676 : RangePair 1676 1677 :=
  onePair 1676 (pair_covered ret_all_complete scope ranks1676 linked (by decide +kernel) 1676 22 (by decide)
    rows1676 rows1825 actual1676 actual1825 refl1676 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1676))

private theorem pair1677 : RangePair 1677 1678 :=
  onePair 1677 (pair_covered ret_all_complete scope ranks1677 linked (by decide +kernel) 1677 22 (by decide)
    rows1677 rows1824 actual1677 actual1824 refl1677 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1677))

private theorem pair1678 : RangePair 1678 1679 :=
  onePair 1678 (pair_covered ret_all_complete scope ranks1678 linked (by decide +kernel) 1678 22 (by decide)
    rows1678 rows1823 actual1678 actual1823 refl1678 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1678))

private theorem pair1679 : RangePair 1679 1680 :=
  onePair 1679 (pair_covered ret_all_complete scope ranks1679 linked (by decide +kernel) 1679 22 (by decide)
    rows1679 rows1822 actual1679 actual1822 refl1679 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1679))

private theorem pair1680 : RangePair 1680 1681 :=
  onePair 1680 (pair_covered ret_all_complete scope ranks1680 linked (by decide +kernel) 1680 22 (by decide)
    rows1680 rows1821 actual1680 actual1821 refl1680 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1680))

private theorem pair1681 : RangePair 1681 1682 :=
  onePair 1681 (pair_covered ret_all_complete scope ranks1681 linked (by decide +kernel) 1681 22 (by decide)
    rows1681 rows1820 actual1681 actual1820 refl1681 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1681))

private theorem pair1682 : RangePair 1682 1683 :=
  onePair 1682 (pair_covered ret_all_complete scope ranks1682 linked (by decide +kernel) 1682 22 (by decide)
    rows1682 rows1819 actual1682 actual1819 refl1682 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1682))

private theorem pair1683 : RangePair 1683 1684 :=
  onePair 1683 (pair_covered ret_all_complete scope ranks1683 linked (by decide +kernel) 1683 22 (by decide)
    rows1683 rows1818 actual1683 actual1818 refl1683 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1683))

private theorem pair1684 : RangePair 1684 1685 :=
  onePair 1684 (pair_covered ret_all_complete scope ranks1684 linked (by decide +kernel) 1684 22 (by decide)
    rows1684 rows1817 actual1684 actual1817 refl1684 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1684))

private theorem pair1685 : RangePair 1685 1686 :=
  onePair 1685 (pair_covered ret_all_complete scope ranks1685 linked (by decide +kernel) 1685 22 (by decide)
    rows1685 rows1816 actual1685 actual1816 refl1685 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1685))

private theorem pair1686 : RangePair 1686 1687 :=
  onePair 1686 (pair_covered ret_all_complete scope ranks1686 linked (by decide +kernel) 1686 22 (by decide)
    rows1686 rows1815 actual1686 actual1815 refl1686 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1686))

private theorem pair1687 : RangePair 1687 1688 :=
  onePair 1687 (pair_covered ret_all_complete scope ranks1687 linked (by decide +kernel) 1687 22 (by decide)
    rows1687 rows1814 actual1687 actual1814 refl1687 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1687))

theorem complete : RangePair 1668 1688 := 
  (joinPair (joinPair (joinPair (joinPair pair1668 pair1669) (joinPair pair1670 (joinPair pair1671 pair1672))) (joinPair (joinPair pair1673 pair1674) (joinPair pair1675 (joinPair pair1676 pair1677)))) (joinPair (joinPair (joinPair pair1678 pair1679) (joinPair pair1680 (joinPair pair1681 pair1682))) (joinPair (joinPair pair1683 pair1684) (joinPair pair1685 (joinPair pair1686 pair1687)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1668_1688
