import Zimin.F42.BlockCatalogue.UpperBlocks.B1570_1591.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1570_1591
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk25344 {r : LabelGraph.Row} (h : r ∈ r025344) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk25472 {r : LabelGraph.Row} (h : r ∈ r025472) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk25600 {r : LabelGraph.Row} (h : r ∈ r025600) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk30080 {r : LabelGraph.Row} (h : r ∈ r030080) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk30208 {r : LabelGraph.Row} (h : r ∈ r030208) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk30336 {r : LabelGraph.Row} (h : r ∈ r030336) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1570 : rows1570 = (r025344.drop 40).take 14 := by decide +kernel
theorem actual1570 (r : LabelGraph.Row) (hr : r ∈ rows1570) : r ∈ blockRows := by
  rw [src1570] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1571 : rows1571 = (r025344.drop 54).take 14 := by decide +kernel
theorem actual1571 (r : LabelGraph.Row) (hr : r ∈ rows1571) : r ∈ blockRows := by
  rw [src1571] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1572 : rows1572 = (r025344.drop 68).take 14 := by decide +kernel
theorem actual1572 (r : LabelGraph.Row) (hr : r ∈ rows1572) : r ∈ blockRows := by
  rw [src1572] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1573 : rows1573 = (r025344.drop 82).take 14 := by decide +kernel
theorem actual1573 (r : LabelGraph.Row) (hr : r ∈ rows1573) : r ∈ blockRows := by
  rw [src1573] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1574 : rows1574 = (r025344.drop 96).take 14 := by decide +kernel
theorem actual1574 (r : LabelGraph.Row) (hr : r ∈ rows1574) : r ∈ blockRows := by
  rw [src1574] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1575 : rows1575 = (r025344.drop 110).take 14 := by decide +kernel
theorem actual1575 (r : LabelGraph.Row) (hr : r ∈ rows1575) : r ∈ blockRows := by
  rw [src1575] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1576 : rows1576 = (r025344.drop 124).take 4 ++ (r025472.drop 0).take 10 := by decide +kernel
theorem actual1576 (r : LabelGraph.Row) (hr : r ∈ rows1576) : r ∈ blockRows := by
  rw [src1576] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk25344 (mem_slice rfl h)) (fun h => chunk25472 (mem_slice rfl h))

private theorem src1577 : rows1577 = (r025472.drop 10).take 14 := by decide +kernel
theorem actual1577 (r : LabelGraph.Row) (hr : r ∈ rows1577) : r ∈ blockRows := by
  rw [src1577] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1578 : rows1578 = (r025472.drop 24).take 14 := by decide +kernel
theorem actual1578 (r : LabelGraph.Row) (hr : r ∈ rows1578) : r ∈ blockRows := by
  rw [src1578] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1579 : rows1579 = (r025472.drop 38).take 14 := by decide +kernel
theorem actual1579 (r : LabelGraph.Row) (hr : r ∈ rows1579) : r ∈ blockRows := by
  rw [src1579] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1580 : rows1580 = (r025472.drop 52).take 14 := by decide +kernel
theorem actual1580 (r : LabelGraph.Row) (hr : r ∈ rows1580) : r ∈ blockRows := by
  rw [src1580] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1581 : rows1581 = (r025472.drop 66).take 14 := by decide +kernel
theorem actual1581 (r : LabelGraph.Row) (hr : r ∈ rows1581) : r ∈ blockRows := by
  rw [src1581] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1582 : rows1582 = (r025472.drop 80).take 14 := by decide +kernel
theorem actual1582 (r : LabelGraph.Row) (hr : r ∈ rows1582) : r ∈ blockRows := by
  rw [src1582] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1583 : rows1583 = (r025472.drop 94).take 14 := by decide +kernel
theorem actual1583 (r : LabelGraph.Row) (hr : r ∈ rows1583) : r ∈ blockRows := by
  rw [src1583] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1584 : rows1584 = (r025472.drop 108).take 14 := by decide +kernel
theorem actual1584 (r : LabelGraph.Row) (hr : r ∈ rows1584) : r ∈ blockRows := by
  rw [src1584] at hr
  exact chunk25472 (mem_slice rfl hr)

private theorem src1585 : rows1585 = (r025472.drop 122).take 6 ++ (r025600.drop 0).take 8 := by decide +kernel
theorem actual1585 (r : LabelGraph.Row) (hr : r ∈ rows1585) : r ∈ blockRows := by
  rw [src1585] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk25472 (mem_slice rfl h)) (fun h => chunk25600 (mem_slice rfl h))

private theorem src1586 : rows1586 = (r025600.drop 8).take 18 := by decide +kernel
theorem actual1586 (r : LabelGraph.Row) (hr : r ∈ rows1586) : r ∈ blockRows := by
  rw [src1586] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1587 : rows1587 = (r025600.drop 26).take 14 := by decide +kernel
theorem actual1587 (r : LabelGraph.Row) (hr : r ∈ rows1587) : r ∈ blockRows := by
  rw [src1587] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1588 : rows1588 = (r025600.drop 40).take 14 := by decide +kernel
theorem actual1588 (r : LabelGraph.Row) (hr : r ∈ rows1588) : r ∈ blockRows := by
  rw [src1588] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1589 : rows1589 = (r025600.drop 54).take 14 := by decide +kernel
theorem actual1589 (r : LabelGraph.Row) (hr : r ∈ rows1589) : r ∈ blockRows := by
  rw [src1589] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1590 : rows1590 = (r025600.drop 68).take 14 := by decide +kernel
theorem actual1590 (r : LabelGraph.Row) (hr : r ∈ rows1590) : r ∈ blockRows := by
  rw [src1590] at hr
  exact chunk25600 (mem_slice rfl hr)

private theorem src1911 : rows1911 = (r030080.drop 52).take 14 := by decide +kernel
theorem actual1911 (r : LabelGraph.Row) (hr : r ∈ rows1911) : r ∈ blockRows := by
  rw [src1911] at hr
  exact chunk30080 (mem_slice rfl hr)

private theorem src1912 : rows1912 = (r030080.drop 66).take 14 := by decide +kernel
theorem actual1912 (r : LabelGraph.Row) (hr : r ∈ rows1912) : r ∈ blockRows := by
  rw [src1912] at hr
  exact chunk30080 (mem_slice rfl hr)

private theorem src1913 : rows1913 = (r030080.drop 80).take 14 := by decide +kernel
theorem actual1913 (r : LabelGraph.Row) (hr : r ∈ rows1913) : r ∈ blockRows := by
  rw [src1913] at hr
  exact chunk30080 (mem_slice rfl hr)

private theorem src1914 : rows1914 = (r030080.drop 94).take 14 := by decide +kernel
theorem actual1914 (r : LabelGraph.Row) (hr : r ∈ rows1914) : r ∈ blockRows := by
  rw [src1914] at hr
  exact chunk30080 (mem_slice rfl hr)

private theorem src1915 : rows1915 = (r030080.drop 108).take 18 := by decide +kernel
theorem actual1915 (r : LabelGraph.Row) (hr : r ∈ rows1915) : r ∈ blockRows := by
  rw [src1915] at hr
  exact chunk30080 (mem_slice rfl hr)

private theorem src1916 : rows1916 = (r030080.drop 126).take 2 ++ (r030208.drop 0).take 12 := by decide +kernel
theorem actual1916 (r : LabelGraph.Row) (hr : r ∈ rows1916) : r ∈ blockRows := by
  rw [src1916] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk30080 (mem_slice rfl h)) (fun h => chunk30208 (mem_slice rfl h))

private theorem src1917 : rows1917 = (r030208.drop 12).take 14 := by decide +kernel
theorem actual1917 (r : LabelGraph.Row) (hr : r ∈ rows1917) : r ∈ blockRows := by
  rw [src1917] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1918 : rows1918 = (r030208.drop 26).take 14 := by decide +kernel
theorem actual1918 (r : LabelGraph.Row) (hr : r ∈ rows1918) : r ∈ blockRows := by
  rw [src1918] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1919 : rows1919 = (r030208.drop 40).take 14 := by decide +kernel
theorem actual1919 (r : LabelGraph.Row) (hr : r ∈ rows1919) : r ∈ blockRows := by
  rw [src1919] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1920 : rows1920 = (r030208.drop 54).take 14 := by decide +kernel
theorem actual1920 (r : LabelGraph.Row) (hr : r ∈ rows1920) : r ∈ blockRows := by
  rw [src1920] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1921 : rows1921 = (r030208.drop 68).take 14 := by decide +kernel
theorem actual1921 (r : LabelGraph.Row) (hr : r ∈ rows1921) : r ∈ blockRows := by
  rw [src1921] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1922 : rows1922 = (r030208.drop 82).take 14 := by decide +kernel
theorem actual1922 (r : LabelGraph.Row) (hr : r ∈ rows1922) : r ∈ blockRows := by
  rw [src1922] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1923 : rows1923 = (r030208.drop 96).take 14 := by decide +kernel
theorem actual1923 (r : LabelGraph.Row) (hr : r ∈ rows1923) : r ∈ blockRows := by
  rw [src1923] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1924 : rows1924 = (r030208.drop 110).take 14 := by decide +kernel
theorem actual1924 (r : LabelGraph.Row) (hr : r ∈ rows1924) : r ∈ blockRows := by
  rw [src1924] at hr
  exact chunk30208 (mem_slice rfl hr)

private theorem src1925 : rows1925 = (r030208.drop 124).take 4 ++ (r030336.drop 0).take 10 := by decide +kernel
theorem actual1925 (r : LabelGraph.Row) (hr : r ∈ rows1925) : r ∈ blockRows := by
  rw [src1925] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk30208 (mem_slice rfl h)) (fun h => chunk30336 (mem_slice rfl h))

private theorem src1926 : rows1926 = (r030336.drop 10).take 14 := by decide +kernel
theorem actual1926 (r : LabelGraph.Row) (hr : r ∈ rows1926) : r ∈ blockRows := by
  rw [src1926] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1927 : rows1927 = (r030336.drop 24).take 14 := by decide +kernel
theorem actual1927 (r : LabelGraph.Row) (hr : r ∈ rows1927) : r ∈ blockRows := by
  rw [src1927] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1928 : rows1928 = (r030336.drop 38).take 14 := by decide +kernel
theorem actual1928 (r : LabelGraph.Row) (hr : r ∈ rows1928) : r ∈ blockRows := by
  rw [src1928] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1929 : rows1929 = (r030336.drop 52).take 14 := by decide +kernel
theorem actual1929 (r : LabelGraph.Row) (hr : r ∈ rows1929) : r ∈ blockRows := by
  rw [src1929] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1930 : rows1930 = (r030336.drop 66).take 14 := by decide +kernel
theorem actual1930 (r : LabelGraph.Row) (hr : r ∈ rows1930) : r ∈ blockRows := by
  rw [src1930] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1931 : rows1931 = (r030336.drop 80).take 14 := by decide +kernel
theorem actual1931 (r : LabelGraph.Row) (hr : r ∈ rows1931) : r ∈ blockRows := by
  rw [src1931] at hr
  exact chunk30336 (mem_slice rfl hr)

theorem refl1570 : ∀ r ∈ rows1570, ∃ q ∈ rows1931, MirrorRow r q :=
  reflectRow_reached rows1570 rows1931 (by decide +kernel)

theorem refl1571 : ∀ r ∈ rows1571, ∃ q ∈ rows1930, MirrorRow r q :=
  reflectRow_reached rows1571 rows1930 (by decide +kernel)

theorem refl1572 : ∀ r ∈ rows1572, ∃ q ∈ rows1929, MirrorRow r q :=
  reflectRow_reached rows1572 rows1929 (by decide +kernel)

theorem refl1573 : ∀ r ∈ rows1573, ∃ q ∈ rows1928, MirrorRow r q :=
  reflectRow_reached rows1573 rows1928 (by decide +kernel)

theorem refl1574 : ∀ r ∈ rows1574, ∃ q ∈ rows1927, MirrorRow r q :=
  reflectRow_reached rows1574 rows1927 (by decide +kernel)

theorem refl1575 : ∀ r ∈ rows1575, ∃ q ∈ rows1926, MirrorRow r q :=
  reflectRow_reached rows1575 rows1926 (by decide +kernel)

theorem refl1576 : ∀ r ∈ rows1576, ∃ q ∈ rows1925, MirrorRow r q :=
  reflectRow_reached rows1576 rows1925 (by decide +kernel)

theorem refl1577 : ∀ r ∈ rows1577, ∃ q ∈ rows1924, MirrorRow r q :=
  reflectRow_reached rows1577 rows1924 (by decide +kernel)

theorem refl1578 : ∀ r ∈ rows1578, ∃ q ∈ rows1923, MirrorRow r q :=
  reflectRow_reached rows1578 rows1923 (by decide +kernel)

theorem refl1579 : ∀ r ∈ rows1579, ∃ q ∈ rows1922, MirrorRow r q :=
  reflectRow_reached rows1579 rows1922 (by decide +kernel)

theorem refl1580 : ∀ r ∈ rows1580, ∃ q ∈ rows1921, MirrorRow r q :=
  reflectRow_reached rows1580 rows1921 (by decide +kernel)

theorem refl1581 : ∀ r ∈ rows1581, ∃ q ∈ rows1920, MirrorRow r q :=
  reflectRow_reached rows1581 rows1920 (by decide +kernel)

theorem refl1582 : ∀ r ∈ rows1582, ∃ q ∈ rows1919, MirrorRow r q :=
  reflectRow_reached rows1582 rows1919 (by decide +kernel)

theorem refl1583 : ∀ r ∈ rows1583, ∃ q ∈ rows1918, MirrorRow r q :=
  reflectRow_reached rows1583 rows1918 (by decide +kernel)

theorem refl1584 : ∀ r ∈ rows1584, ∃ q ∈ rows1917, MirrorRow r q :=
  reflectRow_reached rows1584 rows1917 (by decide +kernel)

theorem refl1585 : ∀ r ∈ rows1585, ∃ q ∈ rows1916, MirrorRow r q :=
  reflectRow_reached rows1585 rows1916 (by decide +kernel)

theorem refl1586 : ∀ r ∈ rows1586, ∃ q ∈ rows1915, MirrorRow r q :=
  reflectRow_reached rows1586 rows1915 (by decide +kernel)

theorem refl1587 : ∀ r ∈ rows1587, ∃ q ∈ rows1914, MirrorRow r q :=
  reflectRow_reached rows1587 rows1914 (by decide +kernel)

theorem refl1588 : ∀ r ∈ rows1588, ∃ q ∈ rows1913, MirrorRow r q :=
  reflectRow_reached rows1588 rows1913 (by decide +kernel)

theorem refl1589 : ∀ r ∈ rows1589, ∃ q ∈ rows1912, MirrorRow r q :=
  reflectRow_reached rows1589 rows1912 (by decide +kernel)

theorem refl1590 : ∀ r ∈ rows1590, ∃ q ∈ rows1911, MirrorRow r q :=
  reflectRow_reached rows1590 rows1911 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1570 : RangePair 1570 1571 :=
  onePair 1570 (pair_covered ret_all_complete scope ranks1570 linked (by decide +kernel) 1570 22 (by decide)
    rows1570 rows1931 actual1570 actual1931 refl1570 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1570))

private theorem pair1571 : RangePair 1571 1572 :=
  onePair 1571 (pair_covered ret_all_complete scope ranks1571 linked (by decide +kernel) 1571 22 (by decide)
    rows1571 rows1930 actual1571 actual1930 refl1571 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1571))

private theorem pair1572 : RangePair 1572 1573 :=
  onePair 1572 (pair_covered ret_all_complete scope ranks1572 linked (by decide +kernel) 1572 22 (by decide)
    rows1572 rows1929 actual1572 actual1929 refl1572 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1572))

private theorem pair1573 : RangePair 1573 1574 :=
  onePair 1573 (pair_covered ret_all_complete scope ranks1573 linked (by decide +kernel) 1573 22 (by decide)
    rows1573 rows1928 actual1573 actual1928 refl1573 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1573))

private theorem pair1574 : RangePair 1574 1575 :=
  onePair 1574 (pair_covered ret_all_complete scope ranks1574 linked (by decide +kernel) 1574 22 (by decide)
    rows1574 rows1927 actual1574 actual1927 refl1574 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1574))

private theorem pair1575 : RangePair 1575 1576 :=
  onePair 1575 (pair_covered ret_all_complete scope ranks1575 linked (by decide +kernel) 1575 22 (by decide)
    rows1575 rows1926 actual1575 actual1926 refl1575 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1575))

private theorem pair1576 : RangePair 1576 1577 :=
  onePair 1576 (pair_covered ret_all_complete scope ranks1576 linked (by decide +kernel) 1576 22 (by decide)
    rows1576 rows1925 actual1576 actual1925 refl1576 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1576))

private theorem pair1577 : RangePair 1577 1578 :=
  onePair 1577 (pair_covered ret_all_complete scope ranks1577 linked (by decide +kernel) 1577 22 (by decide)
    rows1577 rows1924 actual1577 actual1924 refl1577 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1577))

private theorem pair1578 : RangePair 1578 1579 :=
  onePair 1578 (pair_covered ret_all_complete scope ranks1578 linked (by decide +kernel) 1578 22 (by decide)
    rows1578 rows1923 actual1578 actual1923 refl1578 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1578))

private theorem pair1579 : RangePair 1579 1580 :=
  onePair 1579 (pair_covered ret_all_complete scope ranks1579 linked (by decide +kernel) 1579 22 (by decide)
    rows1579 rows1922 actual1579 actual1922 refl1579 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1579))

private theorem pair1580 : RangePair 1580 1581 :=
  onePair 1580 (pair_covered ret_all_complete scope ranks1580 linked (by decide +kernel) 1580 22 (by decide)
    rows1580 rows1921 actual1580 actual1921 refl1580 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1580))

private theorem pair1581 : RangePair 1581 1582 :=
  onePair 1581 (pair_covered ret_all_complete scope ranks1581 linked (by decide +kernel) 1581 22 (by decide)
    rows1581 rows1920 actual1581 actual1920 refl1581 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1581))

private theorem pair1582 : RangePair 1582 1583 :=
  onePair 1582 (pair_covered ret_all_complete scope ranks1582 linked (by decide +kernel) 1582 22 (by decide)
    rows1582 rows1919 actual1582 actual1919 refl1582 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1582))

private theorem pair1583 : RangePair 1583 1584 :=
  onePair 1583 (pair_covered ret_all_complete scope ranks1583 linked (by decide +kernel) 1583 22 (by decide)
    rows1583 rows1918 actual1583 actual1918 refl1583 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1583))

private theorem pair1584 : RangePair 1584 1585 :=
  onePair 1584 (pair_covered ret_all_complete scope ranks1584 linked (by decide +kernel) 1584 22 (by decide)
    rows1584 rows1917 actual1584 actual1917 refl1584 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1584))

private theorem pair1585 : RangePair 1585 1586 :=
  onePair 1585 (pair_covered ret_all_complete scope ranks1585 linked (by decide +kernel) 1585 22 (by decide)
    rows1585 rows1916 actual1585 actual1916 refl1585 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1585))

private theorem pair1586 : RangePair 1586 1587 :=
  onePair 1586 (pair_covered ret_all_complete scope ranks1586 linked (by decide +kernel) 1586 22 (by decide)
    rows1586 rows1915 actual1586 actual1915 refl1586 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1586))

private theorem pair1587 : RangePair 1587 1588 :=
  onePair 1587 (pair_covered ret_all_complete scope ranks1587 linked (by decide +kernel) 1587 22 (by decide)
    rows1587 rows1914 actual1587 actual1914 refl1587 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1587))

private theorem pair1588 : RangePair 1588 1589 :=
  onePair 1588 (pair_covered ret_all_complete scope ranks1588 linked (by decide +kernel) 1588 22 (by decide)
    rows1588 rows1913 actual1588 actual1913 refl1588 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1588))

private theorem pair1589 : RangePair 1589 1590 :=
  onePair 1589 (pair_covered ret_all_complete scope ranks1589 linked (by decide +kernel) 1589 22 (by decide)
    rows1589 rows1912 actual1589 actual1912 refl1589 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1589))

private theorem pair1590 : RangePair 1590 1591 :=
  onePair 1590 (pair_covered ret_all_complete scope ranks1590 linked (by decide +kernel) 1590 22 (by decide)
    rows1590 rows1911 actual1590 actual1911 refl1590 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1590))

theorem complete : RangePair 1570 1591 := 
  (joinPair (joinPair (joinPair (joinPair pair1570 pair1571) (joinPair pair1572 (joinPair pair1573 pair1574))) (joinPair (joinPair pair1575 pair1576) (joinPair pair1577 (joinPair pair1578 pair1579)))) (joinPair (joinPair (joinPair pair1580 pair1581) (joinPair pair1582 (joinPair pair1583 pair1584))) (joinPair (joinPair pair1585 (joinPair pair1586 pair1587)) (joinPair pair1588 (joinPair pair1589 pair1590)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1570_1591
