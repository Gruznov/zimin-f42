import Zimin.F42.BlockCatalogue.UpperBlocks.B1591_1611.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1591_1611
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk25600 {r : LabelGraph.Row} (h : r ∈ r025600) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk25728 {r : LabelGraph.Row} (h : r ∈ r025728) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk25856 {r : LabelGraph.Row} (h : r ∈ r025856) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk29824 {r : LabelGraph.Row} (h : r ∈ r029824) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk29952 {r : LabelGraph.Row} (h : r ∈ r029952) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk30080 {r : LabelGraph.Row} (h : r ∈ r030080) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1591 : rows1591 = (r025600.drop 82).take 14 := by decide +kernel
theorem actual1591 (r : LabelGraph.Row) (hr : r ∈ rows1591) : r ∈ blockRows := by
  rw [src1591] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1592 : rows1592 = (r025600.drop 96).take 14 := by decide +kernel
theorem actual1592 (r : LabelGraph.Row) (hr : r ∈ rows1592) : r ∈ blockRows := by
  rw [src1592] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1593 : rows1593 = (r025600.drop 110).take 14 := by decide +kernel
theorem actual1593 (r : LabelGraph.Row) (hr : r ∈ rows1593) : r ∈ blockRows := by
  rw [src1593] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1594 : rows1594 = (r025600.drop 124).take 4 ++ (r025728.drop 0).take 10 := by decide +kernel
theorem actual1594 (r : LabelGraph.Row) (hr : r ∈ rows1594) : r ∈ blockRows := by
  rw [src1594] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk25600 (mem_slice rfl h)) (fun h => chunk25728 (mem_slice rfl h))

private theorem src1595 : rows1595 = (r025728.drop 10).take 14 := by decide +kernel
theorem actual1595 (r : LabelGraph.Row) (hr : r ∈ rows1595) : r ∈ blockRows := by
  rw [src1595] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1596 : rows1596 = (r025728.drop 24).take 14 := by decide +kernel
theorem actual1596 (r : LabelGraph.Row) (hr : r ∈ rows1596) : r ∈ blockRows := by
  rw [src1596] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1597 : rows1597 = (r025728.drop 38).take 14 := by decide +kernel
theorem actual1597 (r : LabelGraph.Row) (hr : r ∈ rows1597) : r ∈ blockRows := by
  rw [src1597] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1598 : rows1598 = (r025728.drop 52).take 14 := by decide +kernel
theorem actual1598 (r : LabelGraph.Row) (hr : r ∈ rows1598) : r ∈ blockRows := by
  rw [src1598] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1599 : rows1599 = (r025728.drop 66).take 14 := by decide +kernel
theorem actual1599 (r : LabelGraph.Row) (hr : r ∈ rows1599) : r ∈ blockRows := by
  rw [src1599] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1600 : rows1600 = (r025728.drop 80).take 14 := by decide +kernel
theorem actual1600 (r : LabelGraph.Row) (hr : r ∈ rows1600) : r ∈ blockRows := by
  rw [src1600] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1601 : rows1601 = (r025728.drop 94).take 14 := by decide +kernel
theorem actual1601 (r : LabelGraph.Row) (hr : r ∈ rows1601) : r ∈ blockRows := by
  rw [src1601] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1602 : rows1602 = (r025728.drop 108).take 14 := by decide +kernel
theorem actual1602 (r : LabelGraph.Row) (hr : r ∈ rows1602) : r ∈ blockRows := by
  rw [src1602] at hr
  exact chunk25728 (mem_slice rfl hr)

private theorem src1603 : rows1603 = (r025728.drop 122).take 6 ++ (r025856.drop 0).take 4 := by decide +kernel
theorem actual1603 (r : LabelGraph.Row) (hr : r ∈ rows1603) : r ∈ blockRows := by
  rw [src1603] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk25728 (mem_slice rfl h)) (fun h => chunk25856 (mem_slice rfl h))

private theorem src1604 : rows1604 = (r025856.drop 4).take 15 := by decide +kernel
theorem actual1604 (r : LabelGraph.Row) (hr : r ∈ rows1604) : r ∈ blockRows := by
  rw [src1604] at hr
  exact chunk25856 (mem_slice rfl hr)

private theorem src1605 : rows1605 = (r025856.drop 19).take 15 := by decide +kernel
theorem actual1605 (r : LabelGraph.Row) (hr : r ∈ rows1605) : r ∈ blockRows := by
  rw [src1605] at hr
  exact chunk25856 (mem_slice rfl hr)

private theorem src1606 : rows1606 = (r025856.drop 34).take 15 := by decide +kernel
theorem actual1606 (r : LabelGraph.Row) (hr : r ∈ rows1606) : r ∈ blockRows := by
  rw [src1606] at hr
  exact chunk25856 (mem_slice rfl hr)

private theorem src1607 : rows1607 = (r025856.drop 49).take 15 := by decide +kernel
theorem actual1607 (r : LabelGraph.Row) (hr : r ∈ rows1607) : r ∈ blockRows := by
  rw [src1607] at hr
  exact chunk25856 (mem_slice rfl hr)

private theorem src1608 : rows1608 = (r025856.drop 64).take 10 := by decide +kernel
theorem actual1608 (r : LabelGraph.Row) (hr : r ∈ rows1608) : r ∈ blockRows := by
  rw [src1608] at hr
  exact chunk25856 (mem_slice rfl hr)

private theorem src1609 : rows1609 = (r025856.drop 74).take 15 := by decide +kernel
theorem actual1609 (r : LabelGraph.Row) (hr : r ∈ rows1609) : r ∈ blockRows := by
  rw [src1609] at hr
  exact chunk25856 (mem_slice rfl hr)

private theorem src1610 : rows1610 = (r025856.drop 89).take 15 := by decide +kernel
theorem actual1610 (r : LabelGraph.Row) (hr : r ∈ rows1610) : r ∈ blockRows := by
  rw [src1610] at hr
  exact chunk25856 (mem_slice rfl hr)

private theorem src1891 : rows1891 = (r029824.drop 30).take 15 := by decide +kernel
theorem actual1891 (r : LabelGraph.Row) (hr : r ∈ rows1891) : r ∈ blockRows := by
  rw [src1891] at hr
  exact chunk29824 (mem_slice rfl hr)

private theorem src1892 : rows1892 = (r029824.drop 45).take 15 := by decide +kernel
theorem actual1892 (r : LabelGraph.Row) (hr : r ∈ rows1892) : r ∈ blockRows := by
  rw [src1892] at hr
  exact chunk29824 (mem_slice rfl hr)

private theorem src1893 : rows1893 = (r029824.drop 60).take 10 := by decide +kernel
theorem actual1893 (r : LabelGraph.Row) (hr : r ∈ rows1893) : r ∈ blockRows := by
  rw [src1893] at hr
  exact chunk29824 (mem_slice rfl hr)

private theorem src1894 : rows1894 = (r029824.drop 70).take 15 := by decide +kernel
theorem actual1894 (r : LabelGraph.Row) (hr : r ∈ rows1894) : r ∈ blockRows := by
  rw [src1894] at hr
  exact chunk29824 (mem_slice rfl hr)

private theorem src1895 : rows1895 = (r029824.drop 85).take 15 := by decide +kernel
theorem actual1895 (r : LabelGraph.Row) (hr : r ∈ rows1895) : r ∈ blockRows := by
  rw [src1895] at hr
  exact chunk29824 (mem_slice rfl hr)

private theorem src1896 : rows1896 = (r029824.drop 100).take 15 := by decide +kernel
theorem actual1896 (r : LabelGraph.Row) (hr : r ∈ rows1896) : r ∈ blockRows := by
  rw [src1896] at hr
  exact chunk29824 (mem_slice rfl hr)

private theorem src1897 : rows1897 = (r029824.drop 115).take 13 ++ (r029952.drop 0).take 2 := by decide +kernel
theorem actual1897 (r : LabelGraph.Row) (hr : r ∈ rows1897) : r ∈ blockRows := by
  rw [src1897] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk29824 (mem_slice rfl h)) (fun h => chunk29952 (mem_slice rfl h))

private theorem src1898 : rows1898 = (r029952.drop 2).take 10 := by decide +kernel
theorem actual1898 (r : LabelGraph.Row) (hr : r ∈ rows1898) : r ∈ blockRows := by
  rw [src1898] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1899 : rows1899 = (r029952.drop 12).take 14 := by decide +kernel
theorem actual1899 (r : LabelGraph.Row) (hr : r ∈ rows1899) : r ∈ blockRows := by
  rw [src1899] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1900 : rows1900 = (r029952.drop 26).take 14 := by decide +kernel
theorem actual1900 (r : LabelGraph.Row) (hr : r ∈ rows1900) : r ∈ blockRows := by
  rw [src1900] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1901 : rows1901 = (r029952.drop 40).take 14 := by decide +kernel
theorem actual1901 (r : LabelGraph.Row) (hr : r ∈ rows1901) : r ∈ blockRows := by
  rw [src1901] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1902 : rows1902 = (r029952.drop 54).take 14 := by decide +kernel
theorem actual1902 (r : LabelGraph.Row) (hr : r ∈ rows1902) : r ∈ blockRows := by
  rw [src1902] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1903 : rows1903 = (r029952.drop 68).take 14 := by decide +kernel
theorem actual1903 (r : LabelGraph.Row) (hr : r ∈ rows1903) : r ∈ blockRows := by
  rw [src1903] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1904 : rows1904 = (r029952.drop 82).take 14 := by decide +kernel
theorem actual1904 (r : LabelGraph.Row) (hr : r ∈ rows1904) : r ∈ blockRows := by
  rw [src1904] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1905 : rows1905 = (r029952.drop 96).take 14 := by decide +kernel
theorem actual1905 (r : LabelGraph.Row) (hr : r ∈ rows1905) : r ∈ blockRows := by
  rw [src1905] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1906 : rows1906 = (r029952.drop 110).take 14 := by decide +kernel
theorem actual1906 (r : LabelGraph.Row) (hr : r ∈ rows1906) : r ∈ blockRows := by
  rw [src1906] at hr
  exact chunk29952 (mem_slice rfl hr)

private theorem src1907 : rows1907 = (r029952.drop 124).take 4 ++ (r030080.drop 0).take 10 := by decide +kernel
theorem actual1907 (r : LabelGraph.Row) (hr : r ∈ rows1907) : r ∈ blockRows := by
  rw [src1907] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk29952 (mem_slice rfl h)) (fun h => chunk30080 (mem_slice rfl h))

private theorem src1908 : rows1908 = (r030080.drop 10).take 14 := by decide +kernel
theorem actual1908 (r : LabelGraph.Row) (hr : r ∈ rows1908) : r ∈ blockRows := by
  rw [src1908] at hr
  exact chunk30080 (mem_slice rfl hr)

private theorem src1909 : rows1909 = (r030080.drop 24).take 14 := by decide +kernel
theorem actual1909 (r : LabelGraph.Row) (hr : r ∈ rows1909) : r ∈ blockRows := by
  rw [src1909] at hr
  exact chunk30080 (mem_slice rfl hr)

private theorem src1910 : rows1910 = (r030080.drop 38).take 14 := by decide +kernel
theorem actual1910 (r : LabelGraph.Row) (hr : r ∈ rows1910) : r ∈ blockRows := by
  rw [src1910] at hr
  exact chunk30080 (mem_slice rfl hr)

theorem refl1591 : ∀ r ∈ rows1591, ∃ q ∈ rows1910, MirrorRow r q :=
  reflectRow_reached rows1591 rows1910 (by decide +kernel)

theorem refl1592 : ∀ r ∈ rows1592, ∃ q ∈ rows1909, MirrorRow r q :=
  reflectRow_reached rows1592 rows1909 (by decide +kernel)

theorem refl1593 : ∀ r ∈ rows1593, ∃ q ∈ rows1908, MirrorRow r q :=
  reflectRow_reached rows1593 rows1908 (by decide +kernel)

theorem refl1594 : ∀ r ∈ rows1594, ∃ q ∈ rows1907, MirrorRow r q :=
  reflectRow_reached rows1594 rows1907 (by decide +kernel)

theorem refl1595 : ∀ r ∈ rows1595, ∃ q ∈ rows1906, MirrorRow r q :=
  reflectRow_reached rows1595 rows1906 (by decide +kernel)

theorem refl1596 : ∀ r ∈ rows1596, ∃ q ∈ rows1905, MirrorRow r q :=
  reflectRow_reached rows1596 rows1905 (by decide +kernel)

theorem refl1597 : ∀ r ∈ rows1597, ∃ q ∈ rows1904, MirrorRow r q :=
  reflectRow_reached rows1597 rows1904 (by decide +kernel)

theorem refl1598 : ∀ r ∈ rows1598, ∃ q ∈ rows1903, MirrorRow r q :=
  reflectRow_reached rows1598 rows1903 (by decide +kernel)

theorem refl1599 : ∀ r ∈ rows1599, ∃ q ∈ rows1902, MirrorRow r q :=
  reflectRow_reached rows1599 rows1902 (by decide +kernel)

theorem refl1600 : ∀ r ∈ rows1600, ∃ q ∈ rows1901, MirrorRow r q :=
  reflectRow_reached rows1600 rows1901 (by decide +kernel)

theorem refl1601 : ∀ r ∈ rows1601, ∃ q ∈ rows1900, MirrorRow r q :=
  reflectRow_reached rows1601 rows1900 (by decide +kernel)

theorem refl1602 : ∀ r ∈ rows1602, ∃ q ∈ rows1899, MirrorRow r q :=
  reflectRow_reached rows1602 rows1899 (by decide +kernel)

theorem refl1603 : ∀ r ∈ rows1603, ∃ q ∈ rows1898, MirrorRow r q :=
  reflectRow_reached rows1603 rows1898 (by decide +kernel)

theorem refl1604 : ∀ r ∈ rows1604, ∃ q ∈ rows1897, MirrorRow r q :=
  reflectRow_reached rows1604 rows1897 (by decide +kernel)

theorem refl1605 : ∀ r ∈ rows1605, ∃ q ∈ rows1896, MirrorRow r q :=
  reflectRow_reached rows1605 rows1896 (by decide +kernel)

theorem refl1606 : ∀ r ∈ rows1606, ∃ q ∈ rows1895, MirrorRow r q :=
  reflectRow_reached rows1606 rows1895 (by decide +kernel)

theorem refl1607 : ∀ r ∈ rows1607, ∃ q ∈ rows1894, MirrorRow r q :=
  reflectRow_reached rows1607 rows1894 (by decide +kernel)

theorem refl1608 : ∀ r ∈ rows1608, ∃ q ∈ rows1893, MirrorRow r q :=
  reflectRow_reached rows1608 rows1893 (by decide +kernel)

theorem refl1609 : ∀ r ∈ rows1609, ∃ q ∈ rows1892, MirrorRow r q :=
  reflectRow_reached rows1609 rows1892 (by decide +kernel)

theorem refl1610 : ∀ r ∈ rows1610, ∃ q ∈ rows1891, MirrorRow r q :=
  reflectRow_reached rows1610 rows1891 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1591 : RangePair 1591 1592 :=
  onePair 1591 (pair_covered ret_all_complete scope ranks1591 linked (by decide +kernel) 1591 22 (by decide)
    rows1591 rows1910 actual1591 actual1910 refl1591 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1591))

private theorem pair1592 : RangePair 1592 1593 :=
  onePair 1592 (pair_covered ret_all_complete scope ranks1592 linked (by decide +kernel) 1592 22 (by decide)
    rows1592 rows1909 actual1592 actual1909 refl1592 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1592))

private theorem pair1593 : RangePair 1593 1594 :=
  onePair 1593 (pair_covered ret_all_complete scope ranks1593 linked (by decide +kernel) 1593 22 (by decide)
    rows1593 rows1908 actual1593 actual1908 refl1593 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1593))

private theorem pair1594 : RangePair 1594 1595 :=
  onePair 1594 (pair_covered ret_all_complete scope ranks1594 linked (by decide +kernel) 1594 22 (by decide)
    rows1594 rows1907 actual1594 actual1907 refl1594 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1594))

private theorem pair1595 : RangePair 1595 1596 :=
  onePair 1595 (pair_covered ret_all_complete scope ranks1595 linked (by decide +kernel) 1595 22 (by decide)
    rows1595 rows1906 actual1595 actual1906 refl1595 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1595))

private theorem pair1596 : RangePair 1596 1597 :=
  onePair 1596 (pair_covered ret_all_complete scope ranks1596 linked (by decide +kernel) 1596 22 (by decide)
    rows1596 rows1905 actual1596 actual1905 refl1596 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1596))

private theorem pair1597 : RangePair 1597 1598 :=
  onePair 1597 (pair_covered ret_all_complete scope ranks1597 linked (by decide +kernel) 1597 22 (by decide)
    rows1597 rows1904 actual1597 actual1904 refl1597 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1597))

private theorem pair1598 : RangePair 1598 1599 :=
  onePair 1598 (pair_covered ret_all_complete scope ranks1598 linked (by decide +kernel) 1598 22 (by decide)
    rows1598 rows1903 actual1598 actual1903 refl1598 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1598))

private theorem pair1599 : RangePair 1599 1600 :=
  onePair 1599 (pair_covered ret_all_complete scope ranks1599 linked (by decide +kernel) 1599 22 (by decide)
    rows1599 rows1902 actual1599 actual1902 refl1599 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1599))

private theorem pair1600 : RangePair 1600 1601 :=
  onePair 1600 (pair_covered ret_all_complete scope ranks1600 linked (by decide +kernel) 1600 22 (by decide)
    rows1600 rows1901 actual1600 actual1901 refl1600 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1600))

private theorem pair1601 : RangePair 1601 1602 :=
  onePair 1601 (pair_covered ret_all_complete scope ranks1601 linked (by decide +kernel) 1601 22 (by decide)
    rows1601 rows1900 actual1601 actual1900 refl1601 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1601))

private theorem pair1602 : RangePair 1602 1603 :=
  onePair 1602 (pair_covered ret_all_complete scope ranks1602 linked (by decide +kernel) 1602 22 (by decide)
    rows1602 rows1899 actual1602 actual1899 refl1602 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1602))

private theorem pair1603 : RangePair 1603 1604 :=
  onePair 1603 (pair_covered ret_all_complete scope ranks1603 linked (by decide +kernel) 1603 22 (by decide)
    rows1603 rows1898 actual1603 actual1898 refl1603 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1603))

private theorem pair1604 : RangePair 1604 1605 :=
  onePair 1604 (pair_covered ret_all_complete scope ranks1604 linked (by decide +kernel) 1604 22 (by decide)
    rows1604 rows1897 actual1604 actual1897 refl1604 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1604))

private theorem pair1605 : RangePair 1605 1606 :=
  onePair 1605 (pair_covered ret_all_complete scope ranks1605 linked (by decide +kernel) 1605 22 (by decide)
    rows1605 rows1896 actual1605 actual1896 refl1605 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1605))

private theorem pair1606 : RangePair 1606 1607 :=
  onePair 1606 (pair_covered ret_all_complete scope ranks1606 linked (by decide +kernel) 1606 22 (by decide)
    rows1606 rows1895 actual1606 actual1895 refl1606 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1606))

private theorem pair1607 : RangePair 1607 1608 :=
  onePair 1607 (pair_covered ret_all_complete scope ranks1607 linked (by decide +kernel) 1607 22 (by decide)
    rows1607 rows1894 actual1607 actual1894 refl1607 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1607))

private theorem pair1608 : RangePair 1608 1609 :=
  onePair 1608 (pair_covered ret_all_complete scope ranks1608 linked (by decide +kernel) 1608 22 (by decide)
    rows1608 rows1893 actual1608 actual1893 refl1608 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1608))

private theorem pair1609 : RangePair 1609 1610 :=
  onePair 1609 (pair_covered ret_all_complete scope ranks1609 linked (by decide +kernel) 1609 22 (by decide)
    rows1609 rows1892 actual1609 actual1892 refl1609 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1609))

private theorem pair1610 : RangePair 1610 1611 :=
  onePair 1610 (pair_covered ret_all_complete scope ranks1610 linked (by decide +kernel) 1610 22 (by decide)
    rows1610 rows1891 actual1610 actual1891 refl1610 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1610))

theorem complete : RangePair 1591 1611 := 
  (joinPair (joinPair (joinPair (joinPair pair1591 pair1592) (joinPair pair1593 (joinPair pair1594 pair1595))) (joinPair (joinPair pair1596 pair1597) (joinPair pair1598 (joinPair pair1599 pair1600)))) (joinPair (joinPair (joinPair pair1601 pair1602) (joinPair pair1603 (joinPair pair1604 pair1605))) (joinPair (joinPair pair1606 pair1607) (joinPair pair1608 (joinPair pair1609 pair1610)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1591_1611
