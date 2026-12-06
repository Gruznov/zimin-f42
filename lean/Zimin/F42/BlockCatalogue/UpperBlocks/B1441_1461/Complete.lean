import Zimin.F42.BlockCatalogue.UpperBlocks.B1441_1461.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1441_1461
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk23296 {r : LabelGraph.Row} (h : r ∈ r023296) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23424 {r : LabelGraph.Row} (h : r ∈ r023424) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23552 {r : LabelGraph.Row} (h : r ∈ r023552) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk32128 {r : LabelGraph.Row} (h : r ∈ r032128) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk32256 {r : LabelGraph.Row} (h : r ∈ r032256) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk32384 {r : LabelGraph.Row} (h : r ∈ r032384) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1441 : rows1441 = (r023296.drop 44).take 14 := by decide +kernel
theorem actual1441 (r : LabelGraph.Row) (hr : r ∈ rows1441) : r ∈ blockRows := by
  rw [src1441] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src1442 : rows1442 = (r023296.drop 58).take 14 := by decide +kernel
theorem actual1442 (r : LabelGraph.Row) (hr : r ∈ rows1442) : r ∈ blockRows := by
  rw [src1442] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src1443 : rows1443 = (r023296.drop 72).take 14 := by decide +kernel
theorem actual1443 (r : LabelGraph.Row) (hr : r ∈ rows1443) : r ∈ blockRows := by
  rw [src1443] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src1444 : rows1444 = (r023296.drop 86).take 14 := by decide +kernel
theorem actual1444 (r : LabelGraph.Row) (hr : r ∈ rows1444) : r ∈ blockRows := by
  rw [src1444] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src1445 : rows1445 = (r023296.drop 100).take 14 := by decide +kernel
theorem actual1445 (r : LabelGraph.Row) (hr : r ∈ rows1445) : r ∈ blockRows := by
  rw [src1445] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src1446 : rows1446 = (r023296.drop 114).take 14 := by decide +kernel
theorem actual1446 (r : LabelGraph.Row) (hr : r ∈ rows1446) : r ∈ blockRows := by
  rw [src1446] at hr
  exact chunk23296 (mem_slice rfl hr)

private theorem src1447 : rows1447 = (r023424.drop 0).take 14 := by decide +kernel
theorem actual1447 (r : LabelGraph.Row) (hr : r ∈ rows1447) : r ∈ blockRows := by
  rw [src1447] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1448 : rows1448 = (r023424.drop 14).take 14 := by decide +kernel
theorem actual1448 (r : LabelGraph.Row) (hr : r ∈ rows1448) : r ∈ blockRows := by
  rw [src1448] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1449 : rows1449 = (r023424.drop 28).take 14 := by decide +kernel
theorem actual1449 (r : LabelGraph.Row) (hr : r ∈ rows1449) : r ∈ blockRows := by
  rw [src1449] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1450 : rows1450 = (r023424.drop 42).take 14 := by decide +kernel
theorem actual1450 (r : LabelGraph.Row) (hr : r ∈ rows1450) : r ∈ blockRows := by
  rw [src1450] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1451 : rows1451 = (r023424.drop 56).take 14 := by decide +kernel
theorem actual1451 (r : LabelGraph.Row) (hr : r ∈ rows1451) : r ∈ blockRows := by
  rw [src1451] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1452 : rows1452 = (r023424.drop 70).take 14 := by decide +kernel
theorem actual1452 (r : LabelGraph.Row) (hr : r ∈ rows1452) : r ∈ blockRows := by
  rw [src1452] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1453 : rows1453 = (r023424.drop 84).take 14 := by decide +kernel
theorem actual1453 (r : LabelGraph.Row) (hr : r ∈ rows1453) : r ∈ blockRows := by
  rw [src1453] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1454 : rows1454 = (r023424.drop 98).take 14 := by decide +kernel
theorem actual1454 (r : LabelGraph.Row) (hr : r ∈ rows1454) : r ∈ blockRows := by
  rw [src1454] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1455 : rows1455 = (r023424.drop 112).take 7 := by decide +kernel
theorem actual1455 (r : LabelGraph.Row) (hr : r ∈ rows1455) : r ∈ blockRows := by
  rw [src1455] at hr
  exact chunk23424 (mem_slice rfl hr)

private theorem src1456 : rows1456 = (r023424.drop 119).take 9 ++ (r023552.drop 0).take 6 := by decide +kernel
theorem actual1456 (r : LabelGraph.Row) (hr : r ∈ rows1456) : r ∈ blockRows := by
  rw [src1456] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk23424 (mem_slice rfl h)) (fun h => chunk23552 (mem_slice rfl h))

private theorem src1457 : rows1457 = (r023552.drop 6).take 16 := by decide +kernel
theorem actual1457 (r : LabelGraph.Row) (hr : r ∈ rows1457) : r ∈ blockRows := by
  rw [src1457] at hr
  exact chunk23552 (mem_slice rfl hr)

private theorem src1458 : rows1458 = (r023552.drop 22).take 23 := by decide +kernel
theorem actual1458 (r : LabelGraph.Row) (hr : r ∈ rows1458) : r ∈ blockRows := by
  rw [src1458] at hr
  exact chunk23552 (mem_slice rfl hr)

private theorem src1459 : rows1459 = (r023552.drop 45).take 13 := by decide +kernel
theorem actual1459 (r : LabelGraph.Row) (hr : r ∈ rows1459) : r ∈ blockRows := by
  rw [src1459] at hr
  exact chunk23552 (mem_slice rfl hr)

private theorem src1460 : rows1460 = (r023552.drop 58).take 16 := by decide +kernel
theorem actual1460 (r : LabelGraph.Row) (hr : r ∈ rows1460) : r ∈ blockRows := by
  rw [src1460] at hr
  exact chunk23552 (mem_slice rfl hr)

private theorem src2041 : rows2041 = (r032128.drop 60).take 16 := by decide +kernel
theorem actual2041 (r : LabelGraph.Row) (hr : r ∈ rows2041) : r ∈ blockRows := by
  rw [src2041] at hr
  exact chunk32128 (mem_slice rfl hr)

private theorem src2042 : rows2042 = (r032128.drop 76).take 13 := by decide +kernel
theorem actual2042 (r : LabelGraph.Row) (hr : r ∈ rows2042) : r ∈ blockRows := by
  rw [src2042] at hr
  exact chunk32128 (mem_slice rfl hr)

private theorem src2043 : rows2043 = (r032128.drop 89).take 23 := by decide +kernel
theorem actual2043 (r : LabelGraph.Row) (hr : r ∈ rows2043) : r ∈ blockRows := by
  rw [src2043] at hr
  exact chunk32128 (mem_slice rfl hr)

private theorem src2044 : rows2044 = (r032128.drop 112).take 16 := by decide +kernel
theorem actual2044 (r : LabelGraph.Row) (hr : r ∈ rows2044) : r ∈ blockRows := by
  rw [src2044] at hr
  exact chunk32128 (mem_slice rfl hr)

private theorem src2045 : rows2045 = (r032256.drop 0).take 15 := by decide +kernel
theorem actual2045 (r : LabelGraph.Row) (hr : r ∈ rows2045) : r ∈ blockRows := by
  rw [src2045] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2046 : rows2046 = (r032256.drop 15).take 7 := by decide +kernel
theorem actual2046 (r : LabelGraph.Row) (hr : r ∈ rows2046) : r ∈ blockRows := by
  rw [src2046] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2047 : rows2047 = (r032256.drop 22).take 14 := by decide +kernel
theorem actual2047 (r : LabelGraph.Row) (hr : r ∈ rows2047) : r ∈ blockRows := by
  rw [src2047] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2048 : rows2048 = (r032256.drop 36).take 14 := by decide +kernel
theorem actual2048 (r : LabelGraph.Row) (hr : r ∈ rows2048) : r ∈ blockRows := by
  rw [src2048] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2049 : rows2049 = (r032256.drop 50).take 14 := by decide +kernel
theorem actual2049 (r : LabelGraph.Row) (hr : r ∈ rows2049) : r ∈ blockRows := by
  rw [src2049] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2050 : rows2050 = (r032256.drop 64).take 14 := by decide +kernel
theorem actual2050 (r : LabelGraph.Row) (hr : r ∈ rows2050) : r ∈ blockRows := by
  rw [src2050] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2051 : rows2051 = (r032256.drop 78).take 14 := by decide +kernel
theorem actual2051 (r : LabelGraph.Row) (hr : r ∈ rows2051) : r ∈ blockRows := by
  rw [src2051] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2052 : rows2052 = (r032256.drop 92).take 14 := by decide +kernel
theorem actual2052 (r : LabelGraph.Row) (hr : r ∈ rows2052) : r ∈ blockRows := by
  rw [src2052] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2053 : rows2053 = (r032256.drop 106).take 14 := by decide +kernel
theorem actual2053 (r : LabelGraph.Row) (hr : r ∈ rows2053) : r ∈ blockRows := by
  rw [src2053] at hr
  exact chunk32256 (mem_slice rfl hr)

private theorem src2054 : rows2054 = (r032256.drop 120).take 8 ++ (r032384.drop 0).take 6 := by decide +kernel
theorem actual2054 (r : LabelGraph.Row) (hr : r ∈ rows2054) : r ∈ blockRows := by
  rw [src2054] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk32256 (mem_slice rfl h)) (fun h => chunk32384 (mem_slice rfl h))

private theorem src2055 : rows2055 = (r032384.drop 6).take 14 := by decide +kernel
theorem actual2055 (r : LabelGraph.Row) (hr : r ∈ rows2055) : r ∈ blockRows := by
  rw [src2055] at hr
  exact chunk32384 (mem_slice rfl hr)

private theorem src2056 : rows2056 = (r032384.drop 20).take 14 := by decide +kernel
theorem actual2056 (r : LabelGraph.Row) (hr : r ∈ rows2056) : r ∈ blockRows := by
  rw [src2056] at hr
  exact chunk32384 (mem_slice rfl hr)

private theorem src2057 : rows2057 = (r032384.drop 34).take 14 := by decide +kernel
theorem actual2057 (r : LabelGraph.Row) (hr : r ∈ rows2057) : r ∈ blockRows := by
  rw [src2057] at hr
  exact chunk32384 (mem_slice rfl hr)

private theorem src2058 : rows2058 = (r032384.drop 48).take 14 := by decide +kernel
theorem actual2058 (r : LabelGraph.Row) (hr : r ∈ rows2058) : r ∈ blockRows := by
  rw [src2058] at hr
  exact chunk32384 (mem_slice rfl hr)

private theorem src2059 : rows2059 = (r032384.drop 62).take 14 := by decide +kernel
theorem actual2059 (r : LabelGraph.Row) (hr : r ∈ rows2059) : r ∈ blockRows := by
  rw [src2059] at hr
  exact chunk32384 (mem_slice rfl hr)

private theorem src2060 : rows2060 = (r032384.drop 76).take 14 := by decide +kernel
theorem actual2060 (r : LabelGraph.Row) (hr : r ∈ rows2060) : r ∈ blockRows := by
  rw [src2060] at hr
  exact chunk32384 (mem_slice rfl hr)

theorem refl1441 : ∀ r ∈ rows1441, ∃ q ∈ rows2060, MirrorRow r q :=
  reflectRow_reached rows1441 rows2060 (by decide +kernel)

theorem refl1442 : ∀ r ∈ rows1442, ∃ q ∈ rows2059, MirrorRow r q :=
  reflectRow_reached rows1442 rows2059 (by decide +kernel)

theorem refl1443 : ∀ r ∈ rows1443, ∃ q ∈ rows2058, MirrorRow r q :=
  reflectRow_reached rows1443 rows2058 (by decide +kernel)

theorem refl1444 : ∀ r ∈ rows1444, ∃ q ∈ rows2057, MirrorRow r q :=
  reflectRow_reached rows1444 rows2057 (by decide +kernel)

theorem refl1445 : ∀ r ∈ rows1445, ∃ q ∈ rows2056, MirrorRow r q :=
  reflectRow_reached rows1445 rows2056 (by decide +kernel)

theorem refl1446 : ∀ r ∈ rows1446, ∃ q ∈ rows2055, MirrorRow r q :=
  reflectRow_reached rows1446 rows2055 (by decide +kernel)

theorem refl1447 : ∀ r ∈ rows1447, ∃ q ∈ rows2054, MirrorRow r q :=
  reflectRow_reached rows1447 rows2054 (by decide +kernel)

theorem refl1448 : ∀ r ∈ rows1448, ∃ q ∈ rows2053, MirrorRow r q :=
  reflectRow_reached rows1448 rows2053 (by decide +kernel)

theorem refl1449 : ∀ r ∈ rows1449, ∃ q ∈ rows2052, MirrorRow r q :=
  reflectRow_reached rows1449 rows2052 (by decide +kernel)

theorem refl1450 : ∀ r ∈ rows1450, ∃ q ∈ rows2051, MirrorRow r q :=
  reflectRow_reached rows1450 rows2051 (by decide +kernel)

theorem refl1451 : ∀ r ∈ rows1451, ∃ q ∈ rows2050, MirrorRow r q :=
  reflectRow_reached rows1451 rows2050 (by decide +kernel)

theorem refl1452 : ∀ r ∈ rows1452, ∃ q ∈ rows2049, MirrorRow r q :=
  reflectRow_reached rows1452 rows2049 (by decide +kernel)

theorem refl1453 : ∀ r ∈ rows1453, ∃ q ∈ rows2048, MirrorRow r q :=
  reflectRow_reached rows1453 rows2048 (by decide +kernel)

theorem refl1454 : ∀ r ∈ rows1454, ∃ q ∈ rows2047, MirrorRow r q :=
  reflectRow_reached rows1454 rows2047 (by decide +kernel)

theorem refl1455 : ∀ r ∈ rows1455, ∃ q ∈ rows2046, MirrorRow r q :=
  reflectRow_reached rows1455 rows2046 (by decide +kernel)

theorem refl1456 : ∀ r ∈ rows1456, ∃ q ∈ rows2045, MirrorRow r q :=
  reflectRow_reached rows1456 rows2045 (by decide +kernel)

theorem refl1457 : ∀ r ∈ rows1457, ∃ q ∈ rows2044, MirrorRow r q :=
  reflectRow_reached rows1457 rows2044 (by decide +kernel)

theorem refl1458 : ∀ r ∈ rows1458, ∃ q ∈ rows2043, MirrorRow r q :=
  reflectRow_reached rows1458 rows2043 (by decide +kernel)

theorem refl1459 : ∀ r ∈ rows1459, ∃ q ∈ rows2042, MirrorRow r q :=
  reflectRow_reached rows1459 rows2042 (by decide +kernel)

theorem refl1460 : ∀ r ∈ rows1460, ∃ q ∈ rows2041, MirrorRow r q :=
  reflectRow_reached rows1460 rows2041 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1441 : RangePair 1441 1442 :=
  onePair 1441 (pair_covered ret_all_complete scope ranks1441 linked (by decide +kernel) 1441 22 (by decide)
    rows1441 rows2060 actual1441 actual2060 refl1441 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1441))

private theorem pair1442 : RangePair 1442 1443 :=
  onePair 1442 (pair_covered ret_all_complete scope ranks1442 linked (by decide +kernel) 1442 22 (by decide)
    rows1442 rows2059 actual1442 actual2059 refl1442 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1442))

private theorem pair1443 : RangePair 1443 1444 :=
  onePair 1443 (pair_covered ret_all_complete scope ranks1443 linked (by decide +kernel) 1443 22 (by decide)
    rows1443 rows2058 actual1443 actual2058 refl1443 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1443))

private theorem pair1444 : RangePair 1444 1445 :=
  onePair 1444 (pair_covered ret_all_complete scope ranks1444 linked (by decide +kernel) 1444 22 (by decide)
    rows1444 rows2057 actual1444 actual2057 refl1444 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1444))

private theorem pair1445 : RangePair 1445 1446 :=
  onePair 1445 (pair_covered ret_all_complete scope ranks1445 linked (by decide +kernel) 1445 22 (by decide)
    rows1445 rows2056 actual1445 actual2056 refl1445 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1445))

private theorem pair1446 : RangePair 1446 1447 :=
  onePair 1446 (pair_covered ret_all_complete scope ranks1446 linked (by decide +kernel) 1446 22 (by decide)
    rows1446 rows2055 actual1446 actual2055 refl1446 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1446))

private theorem pair1447 : RangePair 1447 1448 :=
  onePair 1447 (pair_covered ret_all_complete scope ranks1447 linked (by decide +kernel) 1447 22 (by decide)
    rows1447 rows2054 actual1447 actual2054 refl1447 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1447))

private theorem pair1448 : RangePair 1448 1449 :=
  onePair 1448 (pair_covered ret_all_complete scope ranks1448 linked (by decide +kernel) 1448 22 (by decide)
    rows1448 rows2053 actual1448 actual2053 refl1448 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1448))

private theorem pair1449 : RangePair 1449 1450 :=
  onePair 1449 (pair_covered ret_all_complete scope ranks1449 linked (by decide +kernel) 1449 22 (by decide)
    rows1449 rows2052 actual1449 actual2052 refl1449 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1449))

private theorem pair1450 : RangePair 1450 1451 :=
  onePair 1450 (pair_covered ret_all_complete scope ranks1450 linked (by decide +kernel) 1450 22 (by decide)
    rows1450 rows2051 actual1450 actual2051 refl1450 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1450))

private theorem pair1451 : RangePair 1451 1452 :=
  onePair 1451 (pair_covered ret_all_complete scope ranks1451 linked (by decide +kernel) 1451 22 (by decide)
    rows1451 rows2050 actual1451 actual2050 refl1451 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1451))

private theorem pair1452 : RangePair 1452 1453 :=
  onePair 1452 (pair_covered ret_all_complete scope ranks1452 linked (by decide +kernel) 1452 22 (by decide)
    rows1452 rows2049 actual1452 actual2049 refl1452 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1452))

private theorem pair1453 : RangePair 1453 1454 :=
  onePair 1453 (pair_covered ret_all_complete scope ranks1453 linked (by decide +kernel) 1453 22 (by decide)
    rows1453 rows2048 actual1453 actual2048 refl1453 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1453))

private theorem pair1454 : RangePair 1454 1455 :=
  onePair 1454 (pair_covered ret_all_complete scope ranks1454 linked (by decide +kernel) 1454 22 (by decide)
    rows1454 rows2047 actual1454 actual2047 refl1454 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1454))

private theorem pair1455 : RangePair 1455 1456 :=
  onePair 1455 (pair_covered ret_all_complete scope ranks1455 linked (by decide +kernel) 1455 22 (by decide)
    rows1455 rows2046 actual1455 actual2046 refl1455 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1455))

private theorem pair1456 : RangePair 1456 1457 :=
  onePair 1456 (pair_covered ret_all_complete scope ranks1456 linked (by decide +kernel) 1456 22 (by decide)
    rows1456 rows2045 actual1456 actual2045 refl1456 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1456))

private theorem pair1457 : RangePair 1457 1458 :=
  onePair 1457 (pair_covered ret_all_complete scope ranks1457 linked (by decide +kernel) 1457 22 (by decide)
    rows1457 rows2044 actual1457 actual2044 refl1457 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1457))

private theorem pair1458 : RangePair 1458 1459 :=
  onePair 1458 (pair_covered ret_all_complete scope ranks1458 linked (by decide +kernel) 1458 22 (by decide)
    rows1458 rows2043 actual1458 actual2043 refl1458 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1458))

private theorem pair1459 : RangePair 1459 1460 :=
  onePair 1459 (pair_covered ret_all_complete scope ranks1459 linked (by decide +kernel) 1459 22 (by decide)
    rows1459 rows2042 actual1459 actual2042 refl1459 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1459))

private theorem pair1460 : RangePair 1460 1461 :=
  onePair 1460 (pair_covered ret_all_complete scope ranks1460 linked (by decide +kernel) 1460 22 (by decide)
    rows1460 rows2041 actual1460 actual2041 refl1460 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1460))

theorem complete : RangePair 1441 1461 := 
  (joinPair (joinPair (joinPair (joinPair pair1441 pair1442) (joinPair pair1443 (joinPair pair1444 pair1445))) (joinPair (joinPair pair1446 pair1447) (joinPair pair1448 (joinPair pair1449 pair1450)))) (joinPair (joinPair (joinPair pair1451 pair1452) (joinPair pair1453 (joinPair pair1454 pair1455))) (joinPair (joinPair pair1456 pair1457) (joinPair pair1458 (joinPair pair1459 pair1460)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1441_1461
