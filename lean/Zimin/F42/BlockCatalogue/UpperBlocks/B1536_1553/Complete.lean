import Zimin.F42.BlockCatalogue.UpperBlocks.B1536_1553.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1536_1553
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk24704 {r : LabelGraph.Row} (h : r ∈ r024704) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk24832 {r : LabelGraph.Row} (h : r ∈ r024832) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk24960 {r : LabelGraph.Row} (h : r ∈ r024960) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk25088 {r : LabelGraph.Row} (h : r ∈ r025088) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk30720 {r : LabelGraph.Row} (h : r ∈ r030720) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk30848 {r : LabelGraph.Row} (h : r ∈ r030848) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk30976 {r : LabelGraph.Row} (h : r ∈ r030976) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1536 : rows1536 = (r024704.drop 114).take 14 := by decide +kernel
theorem actual1536 (r : LabelGraph.Row) (hr : r ∈ rows1536) : r ∈ blockRows := by
  rw [src1536] at hr
  exact chunk24704 (mem_slice rfl hr)

private theorem src1537 : rows1537 = (r024832.drop 0).take 14 := by decide +kernel
theorem actual1537 (r : LabelGraph.Row) (hr : r ∈ rows1537) : r ∈ blockRows := by
  rw [src1537] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1538 : rows1538 = (r024832.drop 14).take 14 := by decide +kernel
theorem actual1538 (r : LabelGraph.Row) (hr : r ∈ rows1538) : r ∈ blockRows := by
  rw [src1538] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1539 : rows1539 = (r024832.drop 28).take 14 := by decide +kernel
theorem actual1539 (r : LabelGraph.Row) (hr : r ∈ rows1539) : r ∈ blockRows := by
  rw [src1539] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1540 : rows1540 = (r024832.drop 42).take 14 := by decide +kernel
theorem actual1540 (r : LabelGraph.Row) (hr : r ∈ rows1540) : r ∈ blockRows := by
  rw [src1540] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1541 : rows1541 = (r024832.drop 56).take 14 := by decide +kernel
theorem actual1541 (r : LabelGraph.Row) (hr : r ∈ rows1541) : r ∈ blockRows := by
  rw [src1541] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1542 : rows1542 = (r024832.drop 70).take 14 := by decide +kernel
theorem actual1542 (r : LabelGraph.Row) (hr : r ∈ rows1542) : r ∈ blockRows := by
  rw [src1542] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1543 : rows1543 = (r024832.drop 84).take 11 := by decide +kernel
theorem actual1543 (r : LabelGraph.Row) (hr : r ∈ rows1543) : r ∈ blockRows := by
  rw [src1543] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1544 : rows1544 = (r024832.drop 95).take 15 := by decide +kernel
theorem actual1544 (r : LabelGraph.Row) (hr : r ∈ rows1544) : r ∈ blockRows := by
  rw [src1544] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1545 : rows1545 = (r024832.drop 110).take 13 := by decide +kernel
theorem actual1545 (r : LabelGraph.Row) (hr : r ∈ rows1545) : r ∈ blockRows := by
  rw [src1545] at hr
  exact chunk24832 (mem_slice rfl hr)

private theorem src1546 : rows1546 = (r024832.drop 123).take 5 ++ (r024960.drop 0).take 16 := by decide +kernel
theorem actual1546 (r : LabelGraph.Row) (hr : r ∈ rows1546) : r ∈ blockRows := by
  rw [src1546] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk24832 (mem_slice rfl h)) (fun h => chunk24960 (mem_slice rfl h))

private theorem src1547 : rows1547 = (r024960.drop 16).take 21 := by decide +kernel
theorem actual1547 (r : LabelGraph.Row) (hr : r ∈ rows1547) : r ∈ blockRows := by
  rw [src1547] at hr
  exact chunk24960 (mem_slice rfl hr)

private theorem src1548 : rows1548 = (r024960.drop 37).take 21 := by decide +kernel
theorem actual1548 (r : LabelGraph.Row) (hr : r ∈ rows1548) : r ∈ blockRows := by
  rw [src1548] at hr
  exact chunk24960 (mem_slice rfl hr)

private theorem src1549 : rows1549 = (r024960.drop 58).take 21 := by decide +kernel
theorem actual1549 (r : LabelGraph.Row) (hr : r ∈ rows1549) : r ∈ blockRows := by
  rw [src1549] at hr
  exact chunk24960 (mem_slice rfl hr)

private theorem src1550 : rows1550 = (r024960.drop 79).take 13 := by decide +kernel
theorem actual1550 (r : LabelGraph.Row) (hr : r ∈ rows1550) : r ∈ blockRows := by
  rw [src1550] at hr
  exact chunk24960 (mem_slice rfl hr)

private theorem src1551 : rows1551 = (r024960.drop 92).take 21 := by decide +kernel
theorem actual1551 (r : LabelGraph.Row) (hr : r ∈ rows1551) : r ∈ blockRows := by
  rw [src1551] at hr
  exact chunk24960 (mem_slice rfl hr)

private theorem src1552 : rows1552 = (r024960.drop 113).take 15 ++ (r025088.drop 0).take 6 := by decide +kernel
theorem actual1552 (r : LabelGraph.Row) (hr : r ∈ rows1552) : r ∈ blockRows := by
  rw [src1552] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk24960 (mem_slice rfl h)) (fun h => chunk25088 (mem_slice rfl h))

private theorem src1949 : rows1949 = (r030720.drop 0).take 21 := by decide +kernel
theorem actual1949 (r : LabelGraph.Row) (hr : r ∈ rows1949) : r ∈ blockRows := by
  rw [src1949] at hr
  exact chunk30720 (mem_slice rfl hr)

private theorem src1950 : rows1950 = (r030720.drop 21).take 21 := by decide +kernel
theorem actual1950 (r : LabelGraph.Row) (hr : r ∈ rows1950) : r ∈ blockRows := by
  rw [src1950] at hr
  exact chunk30720 (mem_slice rfl hr)

private theorem src1951 : rows1951 = (r030720.drop 42).take 13 := by decide +kernel
theorem actual1951 (r : LabelGraph.Row) (hr : r ∈ rows1951) : r ∈ blockRows := by
  rw [src1951] at hr
  exact chunk30720 (mem_slice rfl hr)

private theorem src1952 : rows1952 = (r030720.drop 55).take 21 := by decide +kernel
theorem actual1952 (r : LabelGraph.Row) (hr : r ∈ rows1952) : r ∈ blockRows := by
  rw [src1952] at hr
  exact chunk30720 (mem_slice rfl hr)

private theorem src1953 : rows1953 = (r030720.drop 76).take 21 := by decide +kernel
theorem actual1953 (r : LabelGraph.Row) (hr : r ∈ rows1953) : r ∈ blockRows := by
  rw [src1953] at hr
  exact chunk30720 (mem_slice rfl hr)

private theorem src1954 : rows1954 = (r030720.drop 97).take 21 := by decide +kernel
theorem actual1954 (r : LabelGraph.Row) (hr : r ∈ rows1954) : r ∈ blockRows := by
  rw [src1954] at hr
  exact chunk30720 (mem_slice rfl hr)

private theorem src1955 : rows1955 = (r030720.drop 118).take 10 ++ (r030848.drop 0).take 11 := by decide +kernel
theorem actual1955 (r : LabelGraph.Row) (hr : r ∈ rows1955) : r ∈ blockRows := by
  rw [src1955] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk30720 (mem_slice rfl h)) (fun h => chunk30848 (mem_slice rfl h))

private theorem src1956 : rows1956 = (r030848.drop 11).take 13 := by decide +kernel
theorem actual1956 (r : LabelGraph.Row) (hr : r ∈ rows1956) : r ∈ blockRows := by
  rw [src1956] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1957 : rows1957 = (r030848.drop 24).take 15 := by decide +kernel
theorem actual1957 (r : LabelGraph.Row) (hr : r ∈ rows1957) : r ∈ blockRows := by
  rw [src1957] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1958 : rows1958 = (r030848.drop 39).take 11 := by decide +kernel
theorem actual1958 (r : LabelGraph.Row) (hr : r ∈ rows1958) : r ∈ blockRows := by
  rw [src1958] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1959 : rows1959 = (r030848.drop 50).take 14 := by decide +kernel
theorem actual1959 (r : LabelGraph.Row) (hr : r ∈ rows1959) : r ∈ blockRows := by
  rw [src1959] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1960 : rows1960 = (r030848.drop 64).take 14 := by decide +kernel
theorem actual1960 (r : LabelGraph.Row) (hr : r ∈ rows1960) : r ∈ blockRows := by
  rw [src1960] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1961 : rows1961 = (r030848.drop 78).take 14 := by decide +kernel
theorem actual1961 (r : LabelGraph.Row) (hr : r ∈ rows1961) : r ∈ blockRows := by
  rw [src1961] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1962 : rows1962 = (r030848.drop 92).take 14 := by decide +kernel
theorem actual1962 (r : LabelGraph.Row) (hr : r ∈ rows1962) : r ∈ blockRows := by
  rw [src1962] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1963 : rows1963 = (r030848.drop 106).take 14 := by decide +kernel
theorem actual1963 (r : LabelGraph.Row) (hr : r ∈ rows1963) : r ∈ blockRows := by
  rw [src1963] at hr
  exact chunk30848 (mem_slice rfl hr)

private theorem src1964 : rows1964 = (r030848.drop 120).take 8 ++ (r030976.drop 0).take 6 := by decide +kernel
theorem actual1964 (r : LabelGraph.Row) (hr : r ∈ rows1964) : r ∈ blockRows := by
  rw [src1964] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk30848 (mem_slice rfl h)) (fun h => chunk30976 (mem_slice rfl h))

private theorem src1965 : rows1965 = (r030976.drop 6).take 14 := by decide +kernel
theorem actual1965 (r : LabelGraph.Row) (hr : r ∈ rows1965) : r ∈ blockRows := by
  rw [src1965] at hr
  exact chunk30976 (mem_slice rfl hr)

theorem refl1536 : ∀ r ∈ rows1536, ∃ q ∈ rows1965, MirrorRow r q :=
  reflectRow_reached rows1536 rows1965 (by decide +kernel)

theorem refl1537 : ∀ r ∈ rows1537, ∃ q ∈ rows1964, MirrorRow r q :=
  reflectRow_reached rows1537 rows1964 (by decide +kernel)

theorem refl1538 : ∀ r ∈ rows1538, ∃ q ∈ rows1963, MirrorRow r q :=
  reflectRow_reached rows1538 rows1963 (by decide +kernel)

theorem refl1539 : ∀ r ∈ rows1539, ∃ q ∈ rows1962, MirrorRow r q :=
  reflectRow_reached rows1539 rows1962 (by decide +kernel)

theorem refl1540 : ∀ r ∈ rows1540, ∃ q ∈ rows1961, MirrorRow r q :=
  reflectRow_reached rows1540 rows1961 (by decide +kernel)

theorem refl1541 : ∀ r ∈ rows1541, ∃ q ∈ rows1960, MirrorRow r q :=
  reflectRow_reached rows1541 rows1960 (by decide +kernel)

theorem refl1542 : ∀ r ∈ rows1542, ∃ q ∈ rows1959, MirrorRow r q :=
  reflectRow_reached rows1542 rows1959 (by decide +kernel)

theorem refl1543 : ∀ r ∈ rows1543, ∃ q ∈ rows1958, MirrorRow r q :=
  reflectRow_reached rows1543 rows1958 (by decide +kernel)

theorem refl1544 : ∀ r ∈ rows1544, ∃ q ∈ rows1957, MirrorRow r q :=
  reflectRow_reached rows1544 rows1957 (by decide +kernel)

theorem refl1545 : ∀ r ∈ rows1545, ∃ q ∈ rows1956, MirrorRow r q :=
  reflectRow_reached rows1545 rows1956 (by decide +kernel)

theorem refl1546 : ∀ r ∈ rows1546, ∃ q ∈ rows1955, MirrorRow r q :=
  reflectRow_reached rows1546 rows1955 (by decide +kernel)

theorem refl1547 : ∀ r ∈ rows1547, ∃ q ∈ rows1954, MirrorRow r q :=
  reflectRow_reached rows1547 rows1954 (by decide +kernel)

theorem refl1548 : ∀ r ∈ rows1548, ∃ q ∈ rows1953, MirrorRow r q :=
  reflectRow_reached rows1548 rows1953 (by decide +kernel)

theorem refl1549 : ∀ r ∈ rows1549, ∃ q ∈ rows1952, MirrorRow r q :=
  reflectRow_reached rows1549 rows1952 (by decide +kernel)

theorem refl1550 : ∀ r ∈ rows1550, ∃ q ∈ rows1951, MirrorRow r q :=
  reflectRow_reached rows1550 rows1951 (by decide +kernel)

theorem refl1551 : ∀ r ∈ rows1551, ∃ q ∈ rows1950, MirrorRow r q :=
  reflectRow_reached rows1551 rows1950 (by decide +kernel)

theorem refl1552 : ∀ r ∈ rows1552, ∃ q ∈ rows1949, MirrorRow r q :=
  reflectRow_reached rows1552 rows1949 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1536 : RangePair 1536 1537 :=
  onePair 1536 (pair_covered ret_all_complete scope ranks1536 linked (by decide +kernel) 1536 22 (by decide)
    rows1536 rows1965 actual1536 actual1965 refl1536 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1536))

private theorem pair1537 : RangePair 1537 1538 :=
  onePair 1537 (pair_covered ret_all_complete scope ranks1537 linked (by decide +kernel) 1537 22 (by decide)
    rows1537 rows1964 actual1537 actual1964 refl1537 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1537))

private theorem pair1538 : RangePair 1538 1539 :=
  onePair 1538 (pair_covered ret_all_complete scope ranks1538 linked (by decide +kernel) 1538 22 (by decide)
    rows1538 rows1963 actual1538 actual1963 refl1538 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1538))

private theorem pair1539 : RangePair 1539 1540 :=
  onePair 1539 (pair_covered ret_all_complete scope ranks1539 linked (by decide +kernel) 1539 22 (by decide)
    rows1539 rows1962 actual1539 actual1962 refl1539 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1539))

private theorem pair1540 : RangePair 1540 1541 :=
  onePair 1540 (pair_covered ret_all_complete scope ranks1540 linked (by decide +kernel) 1540 22 (by decide)
    rows1540 rows1961 actual1540 actual1961 refl1540 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1540))

private theorem pair1541 : RangePair 1541 1542 :=
  onePair 1541 (pair_covered ret_all_complete scope ranks1541 linked (by decide +kernel) 1541 22 (by decide)
    rows1541 rows1960 actual1541 actual1960 refl1541 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1541))

private theorem pair1542 : RangePair 1542 1543 :=
  onePair 1542 (pair_covered ret_all_complete scope ranks1542 linked (by decide +kernel) 1542 22 (by decide)
    rows1542 rows1959 actual1542 actual1959 refl1542 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1542))

private theorem pair1543 : RangePair 1543 1544 :=
  onePair 1543 (pair_covered ret_all_complete scope ranks1543 linked (by decide +kernel) 1543 22 (by decide)
    rows1543 rows1958 actual1543 actual1958 refl1543 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1543))

private theorem pair1544 : RangePair 1544 1545 :=
  onePair 1544 (pair_covered ret_all_complete scope ranks1544 linked (by decide +kernel) 1544 22 (by decide)
    rows1544 rows1957 actual1544 actual1957 refl1544 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1544))

private theorem pair1545 : RangePair 1545 1546 :=
  onePair 1545 (pair_covered ret_all_complete scope ranks1545 linked (by decide +kernel) 1545 22 (by decide)
    rows1545 rows1956 actual1545 actual1956 refl1545 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1545))

private theorem pair1546 : RangePair 1546 1547 :=
  onePair 1546 (pair_covered ret_all_complete scope ranks1546 linked (by decide +kernel) 1546 22 (by decide)
    rows1546 rows1955 actual1546 actual1955 refl1546 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1546))

private theorem pair1547 : RangePair 1547 1548 :=
  onePair 1547 (pair_covered ret_all_complete scope ranks1547 linked (by decide +kernel) 1547 22 (by decide)
    rows1547 rows1954 actual1547 actual1954 refl1547 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1547))

private theorem pair1548 : RangePair 1548 1549 :=
  onePair 1548 (pair_covered ret_all_complete scope ranks1548 linked (by decide +kernel) 1548 22 (by decide)
    rows1548 rows1953 actual1548 actual1953 refl1548 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1548))

private theorem pair1549 : RangePair 1549 1550 :=
  onePair 1549 (pair_covered ret_all_complete scope ranks1549 linked (by decide +kernel) 1549 22 (by decide)
    rows1549 rows1952 actual1549 actual1952 refl1549 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1549))

private theorem pair1550 : RangePair 1550 1551 :=
  onePair 1550 (pair_covered ret_all_complete scope ranks1550 linked (by decide +kernel) 1550 22 (by decide)
    rows1550 rows1951 actual1550 actual1951 refl1550 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1550))

private theorem pair1551 : RangePair 1551 1552 :=
  onePair 1551 (pair_covered ret_all_complete scope ranks1551 linked (by decide +kernel) 1551 22 (by decide)
    rows1551 rows1950 actual1551 actual1950 refl1551 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1551))

private theorem pair1552 : RangePair 1552 1553 :=
  onePair 1552 (pair_covered ret_all_complete scope ranks1552 linked (by decide +kernel) 1552 22 (by decide)
    rows1552 rows1949 actual1552 actual1949 refl1552 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1552))

theorem complete : RangePair 1536 1553 := 
  (joinPair (joinPair (joinPair (joinPair pair1536 pair1537) (joinPair pair1538 pair1539)) (joinPair (joinPair pair1540 pair1541) (joinPair pair1542 pair1543))) (joinPair (joinPair (joinPair pair1544 pair1545) (joinPair pair1546 pair1547)) (joinPair (joinPair pair1548 pair1549) (joinPair pair1550 (joinPair pair1551 pair1552)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1536_1553
