import Zimin.F42.BlockCatalogue.UpperBlocks.B1553_1570.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1553_1570
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk25088 {r : LabelGraph.Row} (h : r ∈ r025088) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk25216 {r : LabelGraph.Row} (h : r ∈ r025216) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk25344 {r : LabelGraph.Row} (h : r ∈ r025344) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk30336 {r : LabelGraph.Row} (h : r ∈ r030336) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk30464 {r : LabelGraph.Row} (h : r ∈ r030464) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk30592 {r : LabelGraph.Row} (h : r ∈ r030592) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1553 : rows1553 = (r025088.drop 6).take 21 := by decide +kernel
theorem actual1553 (r : LabelGraph.Row) (hr : r ∈ rows1553) : r ∈ blockRows := by
  rw [src1553] at hr
  exact chunk25088 (mem_slice rfl hr)

private theorem src1554 : rows1554 = (r025088.drop 27).take 21 := by decide +kernel
theorem actual1554 (r : LabelGraph.Row) (hr : r ∈ rows1554) : r ∈ blockRows := by
  rw [src1554] at hr
  exact chunk25088 (mem_slice rfl hr)

private theorem src1555 : rows1555 = (r025088.drop 48).take 13 := by decide +kernel
theorem actual1555 (r : LabelGraph.Row) (hr : r ∈ rows1555) : r ∈ blockRows := by
  rw [src1555] at hr
  exact chunk25088 (mem_slice rfl hr)

private theorem src1556 : rows1556 = (r025088.drop 61).take 21 := by decide +kernel
theorem actual1556 (r : LabelGraph.Row) (hr : r ∈ rows1556) : r ∈ blockRows := by
  rw [src1556] at hr
  exact chunk25088 (mem_slice rfl hr)

private theorem src1557 : rows1557 = (r025088.drop 82).take 21 := by decide +kernel
theorem actual1557 (r : LabelGraph.Row) (hr : r ∈ rows1557) : r ∈ blockRows := by
  rw [src1557] at hr
  exact chunk25088 (mem_slice rfl hr)

private theorem src1558 : rows1558 = (r025088.drop 103).take 21 := by decide +kernel
theorem actual1558 (r : LabelGraph.Row) (hr : r ∈ rows1558) : r ∈ blockRows := by
  rw [src1558] at hr
  exact chunk25088 (mem_slice rfl hr)

private theorem src1559 : rows1559 = (r025088.drop 124).take 4 ++ (r025216.drop 0).take 17 := by decide +kernel
theorem actual1559 (r : LabelGraph.Row) (hr : r ∈ rows1559) : r ∈ blockRows := by
  rw [src1559] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk25088 (mem_slice rfl h)) (fun h => chunk25216 (mem_slice rfl h))

private theorem src1560 : rows1560 = (r025216.drop 17).take 13 := by decide +kernel
theorem actual1560 (r : LabelGraph.Row) (hr : r ∈ rows1560) : r ∈ blockRows := by
  rw [src1560] at hr
  exact chunk25216 (mem_slice rfl hr)

private theorem src1561 : rows1561 = (r025216.drop 30).take 21 := by decide +kernel
theorem actual1561 (r : LabelGraph.Row) (hr : r ∈ rows1561) : r ∈ blockRows := by
  rw [src1561] at hr
  exact chunk25216 (mem_slice rfl hr)

private theorem src1562 : rows1562 = (r025216.drop 51).take 21 := by decide +kernel
theorem actual1562 (r : LabelGraph.Row) (hr : r ∈ rows1562) : r ∈ blockRows := by
  rw [src1562] at hr
  exact chunk25216 (mem_slice rfl hr)

private theorem src1563 : rows1563 = (r025216.drop 72).take 21 := by decide +kernel
theorem actual1563 (r : LabelGraph.Row) (hr : r ∈ rows1563) : r ∈ blockRows := by
  rw [src1563] at hr
  exact chunk25216 (mem_slice rfl hr)

private theorem src1564 : rows1564 = (r025216.drop 93).take 21 := by decide +kernel
theorem actual1564 (r : LabelGraph.Row) (hr : r ∈ rows1564) : r ∈ blockRows := by
  rw [src1564] at hr
  exact chunk25216 (mem_slice rfl hr)

private theorem src1565 : rows1565 = (r025216.drop 114).take 10 := by decide +kernel
theorem actual1565 (r : LabelGraph.Row) (hr : r ∈ rows1565) : r ∈ blockRows := by
  rw [src1565] at hr
  exact chunk25216 (mem_slice rfl hr)

private theorem src1566 : rows1566 = (r025216.drop 124).take 4 ++ (r025344.drop 0).take 6 := by decide +kernel
theorem actual1566 (r : LabelGraph.Row) (hr : r ∈ rows1566) : r ∈ blockRows := by
  rw [src1566] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk25216 (mem_slice rfl h)) (fun h => chunk25344 (mem_slice rfl h))

private theorem src1567 : rows1567 = (r025344.drop 6).take 10 := by decide +kernel
theorem actual1567 (r : LabelGraph.Row) (hr : r ∈ rows1567) : r ∈ blockRows := by
  rw [src1567] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1568 : rows1568 = (r025344.drop 16).take 10 := by decide +kernel
theorem actual1568 (r : LabelGraph.Row) (hr : r ∈ rows1568) : r ∈ blockRows := by
  rw [src1568] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1569 : rows1569 = (r025344.drop 26).take 14 := by decide +kernel
theorem actual1569 (r : LabelGraph.Row) (hr : r ∈ rows1569) : r ∈ blockRows := by
  rw [src1569] at hr
  exact chunk25344 (mem_slice rfl hr)

private theorem src1932 : rows1932 = (r030336.drop 94).take 14 := by decide +kernel
theorem actual1932 (r : LabelGraph.Row) (hr : r ∈ rows1932) : r ∈ blockRows := by
  rw [src1932] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1933 : rows1933 = (r030336.drop 108).take 10 := by decide +kernel
theorem actual1933 (r : LabelGraph.Row) (hr : r ∈ rows1933) : r ∈ blockRows := by
  rw [src1933] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1934 : rows1934 = (r030336.drop 118).take 10 := by decide +kernel
theorem actual1934 (r : LabelGraph.Row) (hr : r ∈ rows1934) : r ∈ blockRows := by
  rw [src1934] at hr
  exact chunk30336 (mem_slice rfl hr)

private theorem src1935 : rows1935 = (r030464.drop 0).take 10 := by decide +kernel
theorem actual1935 (r : LabelGraph.Row) (hr : r ∈ rows1935) : r ∈ blockRows := by
  rw [src1935] at hr
  exact chunk30464 (mem_slice rfl hr)

private theorem src1936 : rows1936 = (r030464.drop 10).take 10 := by decide +kernel
theorem actual1936 (r : LabelGraph.Row) (hr : r ∈ rows1936) : r ∈ blockRows := by
  rw [src1936] at hr
  exact chunk30464 (mem_slice rfl hr)

private theorem src1937 : rows1937 = (r030464.drop 20).take 21 := by decide +kernel
theorem actual1937 (r : LabelGraph.Row) (hr : r ∈ rows1937) : r ∈ blockRows := by
  rw [src1937] at hr
  exact chunk30464 (mem_slice rfl hr)

private theorem src1938 : rows1938 = (r030464.drop 41).take 21 := by decide +kernel
theorem actual1938 (r : LabelGraph.Row) (hr : r ∈ rows1938) : r ∈ blockRows := by
  rw [src1938] at hr
  exact chunk30464 (mem_slice rfl hr)

private theorem src1939 : rows1939 = (r030464.drop 62).take 21 := by decide +kernel
theorem actual1939 (r : LabelGraph.Row) (hr : r ∈ rows1939) : r ∈ blockRows := by
  rw [src1939] at hr
  exact chunk30464 (mem_slice rfl hr)

private theorem src1940 : rows1940 = (r030464.drop 83).take 21 := by decide +kernel
theorem actual1940 (r : LabelGraph.Row) (hr : r ∈ rows1940) : r ∈ blockRows := by
  rw [src1940] at hr
  exact chunk30464 (mem_slice rfl hr)

private theorem src1941 : rows1941 = (r030464.drop 104).take 13 := by decide +kernel
theorem actual1941 (r : LabelGraph.Row) (hr : r ∈ rows1941) : r ∈ blockRows := by
  rw [src1941] at hr
  exact chunk30464 (mem_slice rfl hr)

private theorem src1942 : rows1942 = (r030464.drop 117).take 11 ++ (r030592.drop 0).take 10 := by decide +kernel
theorem actual1942 (r : LabelGraph.Row) (hr : r ∈ rows1942) : r ∈ blockRows := by
  rw [src1942] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk30464 (mem_slice rfl h)) (fun h => chunk30592 (mem_slice rfl h))

private theorem src1943 : rows1943 = (r030592.drop 10).take 21 := by decide +kernel
theorem actual1943 (r : LabelGraph.Row) (hr : r ∈ rows1943) : r ∈ blockRows := by
  rw [src1943] at hr
  exact chunk30592 (mem_slice rfl hr)

private theorem src1944 : rows1944 = (r030592.drop 31).take 21 := by decide +kernel
theorem actual1944 (r : LabelGraph.Row) (hr : r ∈ rows1944) : r ∈ blockRows := by
  rw [src1944] at hr
  exact chunk30592 (mem_slice rfl hr)

private theorem src1945 : rows1945 = (r030592.drop 52).take 21 := by decide +kernel
theorem actual1945 (r : LabelGraph.Row) (hr : r ∈ rows1945) : r ∈ blockRows := by
  rw [src1945] at hr
  exact chunk30592 (mem_slice rfl hr)

private theorem src1946 : rows1946 = (r030592.drop 73).take 13 := by decide +kernel
theorem actual1946 (r : LabelGraph.Row) (hr : r ∈ rows1946) : r ∈ blockRows := by
  rw [src1946] at hr
  exact chunk30592 (mem_slice rfl hr)

private theorem src1947 : rows1947 = (r030592.drop 86).take 21 := by decide +kernel
theorem actual1947 (r : LabelGraph.Row) (hr : r ∈ rows1947) : r ∈ blockRows := by
  rw [src1947] at hr
  exact chunk30592 (mem_slice rfl hr)

private theorem src1948 : rows1948 = (r030592.drop 107).take 21 := by decide +kernel
theorem actual1948 (r : LabelGraph.Row) (hr : r ∈ rows1948) : r ∈ blockRows := by
  rw [src1948] at hr
  exact chunk30592 (mem_slice rfl hr)

theorem refl1553 : ∀ r ∈ rows1553, ∃ q ∈ rows1948, MirrorRow r q :=
  reflectRow_reached rows1553 rows1948 (by decide +kernel)

theorem refl1554 : ∀ r ∈ rows1554, ∃ q ∈ rows1947, MirrorRow r q :=
  reflectRow_reached rows1554 rows1947 (by decide +kernel)

theorem refl1555 : ∀ r ∈ rows1555, ∃ q ∈ rows1946, MirrorRow r q :=
  reflectRow_reached rows1555 rows1946 (by decide +kernel)

theorem refl1556 : ∀ r ∈ rows1556, ∃ q ∈ rows1945, MirrorRow r q :=
  reflectRow_reached rows1556 rows1945 (by decide +kernel)

theorem refl1557 : ∀ r ∈ rows1557, ∃ q ∈ rows1944, MirrorRow r q :=
  reflectRow_reached rows1557 rows1944 (by decide +kernel)

theorem refl1558 : ∀ r ∈ rows1558, ∃ q ∈ rows1943, MirrorRow r q :=
  reflectRow_reached rows1558 rows1943 (by decide +kernel)

theorem refl1559 : ∀ r ∈ rows1559, ∃ q ∈ rows1942, MirrorRow r q :=
  reflectRow_reached rows1559 rows1942 (by decide +kernel)

theorem refl1560 : ∀ r ∈ rows1560, ∃ q ∈ rows1941, MirrorRow r q :=
  reflectRow_reached rows1560 rows1941 (by decide +kernel)

theorem refl1561 : ∀ r ∈ rows1561, ∃ q ∈ rows1940, MirrorRow r q :=
  reflectRow_reached rows1561 rows1940 (by decide +kernel)

theorem refl1562 : ∀ r ∈ rows1562, ∃ q ∈ rows1939, MirrorRow r q :=
  reflectRow_reached rows1562 rows1939 (by decide +kernel)

theorem refl1563 : ∀ r ∈ rows1563, ∃ q ∈ rows1938, MirrorRow r q :=
  reflectRow_reached rows1563 rows1938 (by decide +kernel)

theorem refl1564 : ∀ r ∈ rows1564, ∃ q ∈ rows1937, MirrorRow r q :=
  reflectRow_reached rows1564 rows1937 (by decide +kernel)

theorem refl1565 : ∀ r ∈ rows1565, ∃ q ∈ rows1936, MirrorRow r q :=
  reflectRow_reached rows1565 rows1936 (by decide +kernel)

theorem refl1566 : ∀ r ∈ rows1566, ∃ q ∈ rows1935, MirrorRow r q :=
  reflectRow_reached rows1566 rows1935 (by decide +kernel)

theorem refl1567 : ∀ r ∈ rows1567, ∃ q ∈ rows1934, MirrorRow r q :=
  reflectRow_reached rows1567 rows1934 (by decide +kernel)

theorem refl1568 : ∀ r ∈ rows1568, ∃ q ∈ rows1933, MirrorRow r q :=
  reflectRow_reached rows1568 rows1933 (by decide +kernel)

theorem refl1569 : ∀ r ∈ rows1569, ∃ q ∈ rows1932, MirrorRow r q :=
  reflectRow_reached rows1569 rows1932 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1553 : RangePair 1553 1554 :=
  onePair 1553 (pair_covered ret_all_complete scope ranks1553 linked (by decide +kernel) 1553 22 (by decide)
    rows1553 rows1948 actual1553 actual1948 refl1553 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1553))

private theorem pair1554 : RangePair 1554 1555 :=
  onePair 1554 (pair_covered ret_all_complete scope ranks1554 linked (by decide +kernel) 1554 22 (by decide)
    rows1554 rows1947 actual1554 actual1947 refl1554 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1554))

private theorem pair1555 : RangePair 1555 1556 :=
  onePair 1555 (pair_covered ret_all_complete scope ranks1555 linked (by decide +kernel) 1555 22 (by decide)
    rows1555 rows1946 actual1555 actual1946 refl1555 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1555))

private theorem pair1556 : RangePair 1556 1557 :=
  onePair 1556 (pair_covered ret_all_complete scope ranks1556 linked (by decide +kernel) 1556 22 (by decide)
    rows1556 rows1945 actual1556 actual1945 refl1556 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1556))

private theorem pair1557 : RangePair 1557 1558 :=
  onePair 1557 (pair_covered ret_all_complete scope ranks1557 linked (by decide +kernel) 1557 22 (by decide)
    rows1557 rows1944 actual1557 actual1944 refl1557 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1557))

private theorem pair1558 : RangePair 1558 1559 :=
  onePair 1558 (pair_covered ret_all_complete scope ranks1558 linked (by decide +kernel) 1558 22 (by decide)
    rows1558 rows1943 actual1558 actual1943 refl1558 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1558))

private theorem pair1559 : RangePair 1559 1560 :=
  onePair 1559 (pair_covered ret_all_complete scope ranks1559 linked (by decide +kernel) 1559 22 (by decide)
    rows1559 rows1942 actual1559 actual1942 refl1559 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1559))

private theorem pair1560 : RangePair 1560 1561 :=
  onePair 1560 (pair_covered ret_all_complete scope ranks1560 linked (by decide +kernel) 1560 22 (by decide)
    rows1560 rows1941 actual1560 actual1941 refl1560 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1560))

private theorem pair1561 : RangePair 1561 1562 :=
  onePair 1561 (pair_covered ret_all_complete scope ranks1561 linked (by decide +kernel) 1561 22 (by decide)
    rows1561 rows1940 actual1561 actual1940 refl1561 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1561))

private theorem pair1562 : RangePair 1562 1563 :=
  onePair 1562 (pair_covered ret_all_complete scope ranks1562 linked (by decide +kernel) 1562 22 (by decide)
    rows1562 rows1939 actual1562 actual1939 refl1562 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1562))

private theorem pair1563 : RangePair 1563 1564 :=
  onePair 1563 (pair_covered ret_all_complete scope ranks1563 linked (by decide +kernel) 1563 22 (by decide)
    rows1563 rows1938 actual1563 actual1938 refl1563 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1563))

private theorem pair1564 : RangePair 1564 1565 :=
  onePair 1564 (pair_covered ret_all_complete scope ranks1564 linked (by decide +kernel) 1564 22 (by decide)
    rows1564 rows1937 actual1564 actual1937 refl1564 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1564))

private theorem pair1565 : RangePair 1565 1566 :=
  onePair 1565 (pair_covered ret_all_complete scope ranks1565 linked (by decide +kernel) 1565 22 (by decide)
    rows1565 rows1936 actual1565 actual1936 refl1565 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1565))

private theorem pair1566 : RangePair 1566 1567 :=
  onePair 1566 (pair_covered ret_all_complete scope ranks1566 linked (by decide +kernel) 1566 22 (by decide)
    rows1566 rows1935 actual1566 actual1935 refl1566 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1566))

private theorem pair1567 : RangePair 1567 1568 :=
  onePair 1567 (pair_covered ret_all_complete scope ranks1567 linked (by decide +kernel) 1567 22 (by decide)
    rows1567 rows1934 actual1567 actual1934 refl1567 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1567))

private theorem pair1568 : RangePair 1568 1569 :=
  onePair 1568 (pair_covered ret_all_complete scope ranks1568 linked (by decide +kernel) 1568 22 (by decide)
    rows1568 rows1933 actual1568 actual1933 refl1568 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1568))

private theorem pair1569 : RangePair 1569 1570 :=
  onePair 1569 (pair_covered ret_all_complete scope ranks1569 linked (by decide +kernel) 1569 22 (by decide)
    rows1569 rows1932 actual1569 actual1932 refl1569 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1569))

theorem complete : RangePair 1553 1570 := 
  (joinPair (joinPair (joinPair (joinPair pair1553 pair1554) (joinPair pair1555 pair1556)) (joinPair (joinPair pair1557 pair1558) (joinPair pair1559 pair1560))) (joinPair (joinPair (joinPair pair1561 pair1562) (joinPair pair1563 pair1564)) (joinPair (joinPair pair1565 pair1566) (joinPair pair1567 (joinPair pair1568 pair1569)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1553_1570
