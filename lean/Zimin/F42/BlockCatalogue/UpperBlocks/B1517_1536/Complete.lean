import Zimin.F42.BlockCatalogue.UpperBlocks.B1517_1536.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1517_1536
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk24448 {r : LabelGraph.Row} (h : r ∈ r024448) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk24576 {r : LabelGraph.Row} (h : r ∈ r024576) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk24704 {r : LabelGraph.Row} (h : r ∈ r024704) : r ∈ blockRows := by
  have hs : r ∈ seg024576 := by
    simp only [seg024576, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))

private theorem chunk30976 {r : LabelGraph.Row} (h : r ∈ r030976) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk31104 {r : LabelGraph.Row} (h : r ∈ r031104) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk31232 {r : LabelGraph.Row} (h : r ∈ r031232) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1517 : rows1517 = (r024448.drop 66).take 14 := by decide +kernel
theorem actual1517 (r : LabelGraph.Row) (hr : r ∈ rows1517) : r ∈ blockRows := by
  rw [src1517] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1518 : rows1518 = (r024448.drop 80).take 14 := by decide +kernel
theorem actual1518 (r : LabelGraph.Row) (hr : r ∈ rows1518) : r ∈ blockRows := by
  rw [src1518] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1519 : rows1519 = (r024448.drop 94).take 14 := by decide +kernel
theorem actual1519 (r : LabelGraph.Row) (hr : r ∈ rows1519) : r ∈ blockRows := by
  rw [src1519] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1520 : rows1520 = (r024448.drop 108).take 14 := by decide +kernel
theorem actual1520 (r : LabelGraph.Row) (hr : r ∈ rows1520) : r ∈ blockRows := by
  rw [src1520] at hr
  exact chunk24448 (mem_slice rfl hr)

private theorem src1521 : rows1521 = (r024448.drop 122).take 6 ++ (r024576.drop 0).take 5 := by decide +kernel
theorem actual1521 (r : LabelGraph.Row) (hr : r ∈ rows1521) : r ∈ blockRows := by
  rw [src1521] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk24448 (mem_slice rfl h)) (fun h => chunk24576 (mem_slice rfl h))

private theorem src1522 : rows1522 = (r024576.drop 5).take 15 := by decide +kernel
theorem actual1522 (r : LabelGraph.Row) (hr : r ∈ rows1522) : r ∈ blockRows := by
  rw [src1522] at hr
  exact chunk24576 (mem_slice rfl hr)

private theorem src1523 : rows1523 = (r024576.drop 20).take 16 := by decide +kernel
theorem actual1523 (r : LabelGraph.Row) (hr : r ∈ rows1523) : r ∈ blockRows := by
  rw [src1523] at hr
  exact chunk24576 (mem_slice rfl hr)

private theorem src1524 : rows1524 = (r024576.drop 36).take 23 := by decide +kernel
theorem actual1524 (r : LabelGraph.Row) (hr : r ∈ rows1524) : r ∈ blockRows := by
  rw [src1524] at hr
  exact chunk24576 (mem_slice rfl hr)

private theorem src1525 : rows1525 = (r024576.drop 59).take 13 := by decide +kernel
theorem actual1525 (r : LabelGraph.Row) (hr : r ∈ rows1525) : r ∈ blockRows := by
  rw [src1525] at hr
  exact chunk24576 (mem_slice rfl hr)

private theorem src1526 : rows1526 = (r024576.drop 72).take 16 := by decide +kernel
theorem actual1526 (r : LabelGraph.Row) (hr : r ∈ rows1526) : r ∈ blockRows := by
  rw [src1526] at hr
  exact chunk24576 (mem_slice rfl hr)

private theorem src1527 : rows1527 = (r024576.drop 88).take 23 := by decide +kernel
theorem actual1527 (r : LabelGraph.Row) (hr : r ∈ rows1527) : r ∈ blockRows := by
  rw [src1527] at hr
  exact chunk24576 (mem_slice rfl hr)

private theorem src1528 : rows1528 = (r024576.drop 111).take 13 := by decide +kernel
theorem actual1528 (r : LabelGraph.Row) (hr : r ∈ rows1528) : r ∈ blockRows := by
  rw [src1528] at hr
  exact chunk24576 (mem_slice rfl hr)

private theorem src1529 : rows1529 = (r024576.drop 124).take 4 ++ (r024704.drop 0).take 12 := by decide +kernel
theorem actual1529 (r : LabelGraph.Row) (hr : r ∈ rows1529) : r ∈ blockRows := by
  rw [src1529] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk24576 (mem_slice rfl h)) (fun h => chunk24704 (mem_slice rfl h))

private theorem src1530 : rows1530 = (r024704.drop 12).take 23 := by decide +kernel
theorem actual1530 (r : LabelGraph.Row) (hr : r ∈ rows1530) : r ∈ blockRows := by
  rw [src1530] at hr
  exact chunk24704 (mem_slice rfl hr)

private theorem src1531 : rows1531 = (r024704.drop 35).take 13 := by decide +kernel
theorem actual1531 (r : LabelGraph.Row) (hr : r ∈ rows1531) : r ∈ blockRows := by
  rw [src1531] at hr
  exact chunk24704 (mem_slice rfl hr)

private theorem src1532 : rows1532 = (r024704.drop 48).take 16 := by decide +kernel
theorem actual1532 (r : LabelGraph.Row) (hr : r ∈ rows1532) : r ∈ blockRows := by
  rw [src1532] at hr
  exact chunk24704 (mem_slice rfl hr)

private theorem src1533 : rows1533 = (r024704.drop 64).take 23 := by decide +kernel
theorem actual1533 (r : LabelGraph.Row) (hr : r ∈ rows1533) : r ∈ blockRows := by
  rw [src1533] at hr
  exact chunk24704 (mem_slice rfl hr)

private theorem src1534 : rows1534 = (r024704.drop 87).take 13 := by decide +kernel
theorem actual1534 (r : LabelGraph.Row) (hr : r ∈ rows1534) : r ∈ blockRows := by
  rw [src1534] at hr
  exact chunk24704 (mem_slice rfl hr)

private theorem src1535 : rows1535 = (r024704.drop 100).take 14 := by decide +kernel
theorem actual1535 (r : LabelGraph.Row) (hr : r ∈ rows1535) : r ∈ blockRows := by
  rw [src1535] at hr
  exact chunk24704 (mem_slice rfl hr)

private theorem src1966 : rows1966 = (r030976.drop 20).take 14 := by decide +kernel
theorem actual1966 (r : LabelGraph.Row) (hr : r ∈ rows1966) : r ∈ blockRows := by
  rw [src1966] at hr
  exact chunk30976 (mem_slice rfl hr)

private theorem src1967 : rows1967 = (r030976.drop 34).take 13 := by decide +kernel
theorem actual1967 (r : LabelGraph.Row) (hr : r ∈ rows1967) : r ∈ blockRows := by
  rw [src1967] at hr
  exact chunk30976 (mem_slice rfl hr)

private theorem src1968 : rows1968 = (r030976.drop 47).take 23 := by decide +kernel
theorem actual1968 (r : LabelGraph.Row) (hr : r ∈ rows1968) : r ∈ blockRows := by
  rw [src1968] at hr
  exact chunk30976 (mem_slice rfl hr)

private theorem src1969 : rows1969 = (r030976.drop 70).take 16 := by decide +kernel
theorem actual1969 (r : LabelGraph.Row) (hr : r ∈ rows1969) : r ∈ blockRows := by
  rw [src1969] at hr
  exact chunk30976 (mem_slice rfl hr)

private theorem src1970 : rows1970 = (r030976.drop 86).take 13 := by decide +kernel
theorem actual1970 (r : LabelGraph.Row) (hr : r ∈ rows1970) : r ∈ blockRows := by
  rw [src1970] at hr
  exact chunk30976 (mem_slice rfl hr)

private theorem src1971 : rows1971 = (r030976.drop 99).take 23 := by decide +kernel
theorem actual1971 (r : LabelGraph.Row) (hr : r ∈ rows1971) : r ∈ blockRows := by
  rw [src1971] at hr
  exact chunk30976 (mem_slice rfl hr)

private theorem src1972 : rows1972 = (r030976.drop 122).take 6 ++ (r031104.drop 0).take 10 := by decide +kernel
theorem actual1972 (r : LabelGraph.Row) (hr : r ∈ rows1972) : r ∈ blockRows := by
  rw [src1972] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk30976 (mem_slice rfl h)) (fun h => chunk31104 (mem_slice rfl h))

private theorem src1973 : rows1973 = (r031104.drop 10).take 13 := by decide +kernel
theorem actual1973 (r : LabelGraph.Row) (hr : r ∈ rows1973) : r ∈ blockRows := by
  rw [src1973] at hr
  exact chunk31104 (mem_slice rfl hr)

private theorem src1974 : rows1974 = (r031104.drop 23).take 23 := by decide +kernel
theorem actual1974 (r : LabelGraph.Row) (hr : r ∈ rows1974) : r ∈ blockRows := by
  rw [src1974] at hr
  exact chunk31104 (mem_slice rfl hr)

private theorem src1975 : rows1975 = (r031104.drop 46).take 16 := by decide +kernel
theorem actual1975 (r : LabelGraph.Row) (hr : r ∈ rows1975) : r ∈ blockRows := by
  rw [src1975] at hr
  exact chunk31104 (mem_slice rfl hr)

private theorem src1976 : rows1976 = (r031104.drop 62).take 13 := by decide +kernel
theorem actual1976 (r : LabelGraph.Row) (hr : r ∈ rows1976) : r ∈ blockRows := by
  rw [src1976] at hr
  exact chunk31104 (mem_slice rfl hr)

private theorem src1977 : rows1977 = (r031104.drop 75).take 23 := by decide +kernel
theorem actual1977 (r : LabelGraph.Row) (hr : r ∈ rows1977) : r ∈ blockRows := by
  rw [src1977] at hr
  exact chunk31104 (mem_slice rfl hr)

private theorem src1978 : rows1978 = (r031104.drop 98).take 16 := by decide +kernel
theorem actual1978 (r : LabelGraph.Row) (hr : r ∈ rows1978) : r ∈ blockRows := by
  rw [src1978] at hr
  exact chunk31104 (mem_slice rfl hr)

private theorem src1979 : rows1979 = (r031104.drop 114).take 14 ++ (r031232.drop 0).take 1 := by decide +kernel
theorem actual1979 (r : LabelGraph.Row) (hr : r ∈ rows1979) : r ∈ blockRows := by
  rw [src1979] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk31104 (mem_slice rfl h)) (fun h => chunk31232 (mem_slice rfl h))

private theorem src1980 : rows1980 = (r031232.drop 1).take 11 := by decide +kernel
theorem actual1980 (r : LabelGraph.Row) (hr : r ∈ rows1980) : r ∈ blockRows := by
  rw [src1980] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1981 : rows1981 = (r031232.drop 12).take 14 := by decide +kernel
theorem actual1981 (r : LabelGraph.Row) (hr : r ∈ rows1981) : r ∈ blockRows := by
  rw [src1981] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1982 : rows1982 = (r031232.drop 26).take 14 := by decide +kernel
theorem actual1982 (r : LabelGraph.Row) (hr : r ∈ rows1982) : r ∈ blockRows := by
  rw [src1982] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1983 : rows1983 = (r031232.drop 40).take 14 := by decide +kernel
theorem actual1983 (r : LabelGraph.Row) (hr : r ∈ rows1983) : r ∈ blockRows := by
  rw [src1983] at hr
  exact chunk31232 (mem_slice rfl hr)

private theorem src1984 : rows1984 = (r031232.drop 54).take 14 := by decide +kernel
theorem actual1984 (r : LabelGraph.Row) (hr : r ∈ rows1984) : r ∈ blockRows := by
  rw [src1984] at hr
  exact chunk31232 (mem_slice rfl hr)

theorem refl1517 : ∀ r ∈ rows1517, ∃ q ∈ rows1984, MirrorRow r q :=
  reflectRow_reached rows1517 rows1984 (by decide +kernel)

theorem refl1518 : ∀ r ∈ rows1518, ∃ q ∈ rows1983, MirrorRow r q :=
  reflectRow_reached rows1518 rows1983 (by decide +kernel)

theorem refl1519 : ∀ r ∈ rows1519, ∃ q ∈ rows1982, MirrorRow r q :=
  reflectRow_reached rows1519 rows1982 (by decide +kernel)

theorem refl1520 : ∀ r ∈ rows1520, ∃ q ∈ rows1981, MirrorRow r q :=
  reflectRow_reached rows1520 rows1981 (by decide +kernel)

theorem refl1521 : ∀ r ∈ rows1521, ∃ q ∈ rows1980, MirrorRow r q :=
  reflectRow_reached rows1521 rows1980 (by decide +kernel)

theorem refl1522 : ∀ r ∈ rows1522, ∃ q ∈ rows1979, MirrorRow r q :=
  reflectRow_reached rows1522 rows1979 (by decide +kernel)

theorem refl1523 : ∀ r ∈ rows1523, ∃ q ∈ rows1978, MirrorRow r q :=
  reflectRow_reached rows1523 rows1978 (by decide +kernel)

theorem refl1524 : ∀ r ∈ rows1524, ∃ q ∈ rows1977, MirrorRow r q :=
  reflectRow_reached rows1524 rows1977 (by decide +kernel)

theorem refl1525 : ∀ r ∈ rows1525, ∃ q ∈ rows1976, MirrorRow r q :=
  reflectRow_reached rows1525 rows1976 (by decide +kernel)

theorem refl1526 : ∀ r ∈ rows1526, ∃ q ∈ rows1975, MirrorRow r q :=
  reflectRow_reached rows1526 rows1975 (by decide +kernel)

theorem refl1527 : ∀ r ∈ rows1527, ∃ q ∈ rows1974, MirrorRow r q :=
  reflectRow_reached rows1527 rows1974 (by decide +kernel)

theorem refl1528 : ∀ r ∈ rows1528, ∃ q ∈ rows1973, MirrorRow r q :=
  reflectRow_reached rows1528 rows1973 (by decide +kernel)

theorem refl1529 : ∀ r ∈ rows1529, ∃ q ∈ rows1972, MirrorRow r q :=
  reflectRow_reached rows1529 rows1972 (by decide +kernel)

theorem refl1530 : ∀ r ∈ rows1530, ∃ q ∈ rows1971, MirrorRow r q :=
  reflectRow_reached rows1530 rows1971 (by decide +kernel)

theorem refl1531 : ∀ r ∈ rows1531, ∃ q ∈ rows1970, MirrorRow r q :=
  reflectRow_reached rows1531 rows1970 (by decide +kernel)

theorem refl1532 : ∀ r ∈ rows1532, ∃ q ∈ rows1969, MirrorRow r q :=
  reflectRow_reached rows1532 rows1969 (by decide +kernel)

theorem refl1533 : ∀ r ∈ rows1533, ∃ q ∈ rows1968, MirrorRow r q :=
  reflectRow_reached rows1533 rows1968 (by decide +kernel)

theorem refl1534 : ∀ r ∈ rows1534, ∃ q ∈ rows1967, MirrorRow r q :=
  reflectRow_reached rows1534 rows1967 (by decide +kernel)

theorem refl1535 : ∀ r ∈ rows1535, ∃ q ∈ rows1966, MirrorRow r q :=
  reflectRow_reached rows1535 rows1966 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1517 : RangePair 1517 1518 :=
  onePair 1517 (pair_covered ret_all_complete scope ranks1517 linked (by decide +kernel) 1517 22 (by decide)
    rows1517 rows1984 actual1517 actual1984 refl1517 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1517))

private theorem pair1518 : RangePair 1518 1519 :=
  onePair 1518 (pair_covered ret_all_complete scope ranks1518 linked (by decide +kernel) 1518 22 (by decide)
    rows1518 rows1983 actual1518 actual1983 refl1518 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1518))

private theorem pair1519 : RangePair 1519 1520 :=
  onePair 1519 (pair_covered ret_all_complete scope ranks1519 linked (by decide +kernel) 1519 22 (by decide)
    rows1519 rows1982 actual1519 actual1982 refl1519 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1519))

private theorem pair1520 : RangePair 1520 1521 :=
  onePair 1520 (pair_covered ret_all_complete scope ranks1520 linked (by decide +kernel) 1520 22 (by decide)
    rows1520 rows1981 actual1520 actual1981 refl1520 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1520))

private theorem pair1521 : RangePair 1521 1522 :=
  onePair 1521 (pair_covered ret_all_complete scope ranks1521 linked (by decide +kernel) 1521 22 (by decide)
    rows1521 rows1980 actual1521 actual1980 refl1521 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1521))

private theorem pair1522 : RangePair 1522 1523 :=
  onePair 1522 (pair_covered ret_all_complete scope ranks1522 linked (by decide +kernel) 1522 22 (by decide)
    rows1522 rows1979 actual1522 actual1979 refl1522 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1522))

private theorem pair1523 : RangePair 1523 1524 :=
  onePair 1523 (pair_covered ret_all_complete scope ranks1523 linked (by decide +kernel) 1523 22 (by decide)
    rows1523 rows1978 actual1523 actual1978 refl1523 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1523))

private theorem pair1524 : RangePair 1524 1525 :=
  onePair 1524 (pair_covered ret_all_complete scope ranks1524 linked (by decide +kernel) 1524 22 (by decide)
    rows1524 rows1977 actual1524 actual1977 refl1524 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1524))

private theorem pair1525 : RangePair 1525 1526 :=
  onePair 1525 (pair_covered ret_all_complete scope ranks1525 linked (by decide +kernel) 1525 22 (by decide)
    rows1525 rows1976 actual1525 actual1976 refl1525 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1525))

private theorem pair1526 : RangePair 1526 1527 :=
  onePair 1526 (pair_covered ret_all_complete scope ranks1526 linked (by decide +kernel) 1526 22 (by decide)
    rows1526 rows1975 actual1526 actual1975 refl1526 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1526))

private theorem pair1527 : RangePair 1527 1528 :=
  onePair 1527 (pair_covered ret_all_complete scope ranks1527 linked (by decide +kernel) 1527 22 (by decide)
    rows1527 rows1974 actual1527 actual1974 refl1527 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1527))

private theorem pair1528 : RangePair 1528 1529 :=
  onePair 1528 (pair_covered ret_all_complete scope ranks1528 linked (by decide +kernel) 1528 22 (by decide)
    rows1528 rows1973 actual1528 actual1973 refl1528 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1528))

private theorem pair1529 : RangePair 1529 1530 :=
  onePair 1529 (pair_covered ret_all_complete scope ranks1529 linked (by decide +kernel) 1529 22 (by decide)
    rows1529 rows1972 actual1529 actual1972 refl1529 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1529))

private theorem pair1530 : RangePair 1530 1531 :=
  onePair 1530 (pair_covered ret_all_complete scope ranks1530 linked (by decide +kernel) 1530 22 (by decide)
    rows1530 rows1971 actual1530 actual1971 refl1530 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1530))

private theorem pair1531 : RangePair 1531 1532 :=
  onePair 1531 (pair_covered ret_all_complete scope ranks1531 linked (by decide +kernel) 1531 22 (by decide)
    rows1531 rows1970 actual1531 actual1970 refl1531 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1531))

private theorem pair1532 : RangePair 1532 1533 :=
  onePair 1532 (pair_covered ret_all_complete scope ranks1532 linked (by decide +kernel) 1532 22 (by decide)
    rows1532 rows1969 actual1532 actual1969 refl1532 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1532))

private theorem pair1533 : RangePair 1533 1534 :=
  onePair 1533 (pair_covered ret_all_complete scope ranks1533 linked (by decide +kernel) 1533 22 (by decide)
    rows1533 rows1968 actual1533 actual1968 refl1533 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1533))

private theorem pair1534 : RangePair 1534 1535 :=
  onePair 1534 (pair_covered ret_all_complete scope ranks1534 linked (by decide +kernel) 1534 22 (by decide)
    rows1534 rows1967 actual1534 actual1967 refl1534 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1534))

private theorem pair1535 : RangePair 1535 1536 :=
  onePair 1535 (pair_covered ret_all_complete scope ranks1535 linked (by decide +kernel) 1535 22 (by decide)
    rows1535 rows1966 actual1535 actual1966 refl1535 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1535))

theorem complete : RangePair 1517 1536 := 
  (joinPair (joinPair (joinPair (joinPair pair1517 pair1518) (joinPair pair1519 pair1520)) (joinPair (joinPair pair1521 pair1522) (joinPair pair1523 (joinPair pair1524 pair1525)))) (joinPair (joinPair (joinPair pair1526 pair1527) (joinPair pair1528 (joinPair pair1529 pair1530))) (joinPair (joinPair pair1531 pair1532) (joinPair pair1533 (joinPair pair1534 pair1535)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1517_1536
