import Zimin.F42.BlockCatalogue.UpperBlocks.B1461_1480.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1461_1480
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk23552 {r : LabelGraph.Row} (h : r ∈ r023552) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23680 {r : LabelGraph.Row} (h : r ∈ r023680) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk23808 {r : LabelGraph.Row} (h : r ∈ r023808) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk31872 {r : LabelGraph.Row} (h : r ∈ r031872) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk32000 {r : LabelGraph.Row} (h : r ∈ r032000) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem chunk32128 {r : LabelGraph.Row} (h : r ∈ r032128) : r ∈ blockRows := by
  have hs : r ∈ seg028672 := by
    simp only [seg028672, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))

private theorem src1461 : rows1461 = (r023552.drop 74).take 23 := by decide +kernel
theorem actual1461 (r : LabelGraph.Row) (hr : r ∈ rows1461) : r ∈ blockRows := by
  rw [src1461] at hr
  exact chunk23552 (mem_slice rfl hr)

private theorem src1462 : rows1462 = (r023552.drop 97).take 13 := by decide +kernel
theorem actual1462 (r : LabelGraph.Row) (hr : r ∈ rows1462) : r ∈ blockRows := by
  rw [src1462] at hr
  exact chunk23552 (mem_slice rfl hr)

private theorem src1463 : rows1463 = (r023552.drop 110).take 16 := by decide +kernel
theorem actual1463 (r : LabelGraph.Row) (hr : r ∈ rows1463) : r ∈ blockRows := by
  rw [src1463] at hr
  exact chunk23552 (mem_slice rfl hr)

private theorem src1464 : rows1464 = (r023552.drop 126).take 2 ++ (r023680.drop 0).take 21 := by decide +kernel
theorem actual1464 (r : LabelGraph.Row) (hr : r ∈ rows1464) : r ∈ blockRows := by
  rw [src1464] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk23552 (mem_slice rfl h)) (fun h => chunk23680 (mem_slice rfl h))

private theorem src1465 : rows1465 = (r023680.drop 21).take 13 := by decide +kernel
theorem actual1465 (r : LabelGraph.Row) (hr : r ∈ rows1465) : r ∈ blockRows := by
  rw [src1465] at hr
  exact chunk23680 (mem_slice rfl hr)

private theorem src1466 : rows1466 = (r023680.drop 34).take 16 := by decide +kernel
theorem actual1466 (r : LabelGraph.Row) (hr : r ∈ rows1466) : r ∈ blockRows := by
  rw [src1466] at hr
  exact chunk23680 (mem_slice rfl hr)

private theorem src1467 : rows1467 = (r023680.drop 50).take 23 := by decide +kernel
theorem actual1467 (r : LabelGraph.Row) (hr : r ∈ rows1467) : r ∈ blockRows := by
  rw [src1467] at hr
  exact chunk23680 (mem_slice rfl hr)

private theorem src1468 : rows1468 = (r023680.drop 73).take 13 := by decide +kernel
theorem actual1468 (r : LabelGraph.Row) (hr : r ∈ rows1468) : r ∈ blockRows := by
  rw [src1468] at hr
  exact chunk23680 (mem_slice rfl hr)

private theorem src1469 : rows1469 = (r023680.drop 86).take 14 := by decide +kernel
theorem actual1469 (r : LabelGraph.Row) (hr : r ∈ rows1469) : r ∈ blockRows := by
  rw [src1469] at hr
  exact chunk23680 (mem_slice rfl hr)

private theorem src1470 : rows1470 = (r023680.drop 100).take 14 := by decide +kernel
theorem actual1470 (r : LabelGraph.Row) (hr : r ∈ rows1470) : r ∈ blockRows := by
  rw [src1470] at hr
  exact chunk23680 (mem_slice rfl hr)

private theorem src1471 : rows1471 = (r023680.drop 114).take 14 := by decide +kernel
theorem actual1471 (r : LabelGraph.Row) (hr : r ∈ rows1471) : r ∈ blockRows := by
  rw [src1471] at hr
  exact chunk23680 (mem_slice rfl hr)

private theorem src1472 : rows1472 = (r023808.drop 0).take 14 := by decide +kernel
theorem actual1472 (r : LabelGraph.Row) (hr : r ∈ rows1472) : r ∈ blockRows := by
  rw [src1472] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src1473 : rows1473 = (r023808.drop 14).take 14 := by decide +kernel
theorem actual1473 (r : LabelGraph.Row) (hr : r ∈ rows1473) : r ∈ blockRows := by
  rw [src1473] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src1474 : rows1474 = (r023808.drop 28).take 14 := by decide +kernel
theorem actual1474 (r : LabelGraph.Row) (hr : r ∈ rows1474) : r ∈ blockRows := by
  rw [src1474] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src1475 : rows1475 = (r023808.drop 42).take 14 := by decide +kernel
theorem actual1475 (r : LabelGraph.Row) (hr : r ∈ rows1475) : r ∈ blockRows := by
  rw [src1475] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src1476 : rows1476 = (r023808.drop 56).take 14 := by decide +kernel
theorem actual1476 (r : LabelGraph.Row) (hr : r ∈ rows1476) : r ∈ blockRows := by
  rw [src1476] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src1477 : rows1477 = (r023808.drop 70).take 11 := by decide +kernel
theorem actual1477 (r : LabelGraph.Row) (hr : r ∈ rows1477) : r ∈ blockRows := by
  rw [src1477] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src1478 : rows1478 = (r023808.drop 81).take 15 := by decide +kernel
theorem actual1478 (r : LabelGraph.Row) (hr : r ∈ rows1478) : r ∈ blockRows := by
  rw [src1478] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src1479 : rows1479 = (r023808.drop 96).take 16 := by decide +kernel
theorem actual1479 (r : LabelGraph.Row) (hr : r ∈ rows1479) : r ∈ blockRows := by
  rw [src1479] at hr
  exact chunk23808 (mem_slice rfl hr)

private theorem src2022 : rows2022 = (r031872.drop 22).take 16 := by decide +kernel
theorem actual2022 (r : LabelGraph.Row) (hr : r ∈ rows2022) : r ∈ blockRows := by
  rw [src2022] at hr
  exact chunk31872 (mem_slice rfl hr)

private theorem src2023 : rows2023 = (r031872.drop 38).take 15 := by decide +kernel
theorem actual2023 (r : LabelGraph.Row) (hr : r ∈ rows2023) : r ∈ blockRows := by
  rw [src2023] at hr
  exact chunk31872 (mem_slice rfl hr)

private theorem src2024 : rows2024 = (r031872.drop 53).take 11 := by decide +kernel
theorem actual2024 (r : LabelGraph.Row) (hr : r ∈ rows2024) : r ∈ blockRows := by
  rw [src2024] at hr
  exact chunk31872 (mem_slice rfl hr)

private theorem src2025 : rows2025 = (r031872.drop 64).take 14 := by decide +kernel
theorem actual2025 (r : LabelGraph.Row) (hr : r ∈ rows2025) : r ∈ blockRows := by
  rw [src2025] at hr
  exact chunk31872 (mem_slice rfl hr)

private theorem src2026 : rows2026 = (r031872.drop 78).take 14 := by decide +kernel
theorem actual2026 (r : LabelGraph.Row) (hr : r ∈ rows2026) : r ∈ blockRows := by
  rw [src2026] at hr
  exact chunk31872 (mem_slice rfl hr)

private theorem src2027 : rows2027 = (r031872.drop 92).take 14 := by decide +kernel
theorem actual2027 (r : LabelGraph.Row) (hr : r ∈ rows2027) : r ∈ blockRows := by
  rw [src2027] at hr
  exact chunk31872 (mem_slice rfl hr)

private theorem src2028 : rows2028 = (r031872.drop 106).take 14 := by decide +kernel
theorem actual2028 (r : LabelGraph.Row) (hr : r ∈ rows2028) : r ∈ blockRows := by
  rw [src2028] at hr
  exact chunk31872 (mem_slice rfl hr)

private theorem src2029 : rows2029 = (r031872.drop 120).take 8 ++ (r032000.drop 0).take 6 := by decide +kernel
theorem actual2029 (r : LabelGraph.Row) (hr : r ∈ rows2029) : r ∈ blockRows := by
  rw [src2029] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk31872 (mem_slice rfl h)) (fun h => chunk32000 (mem_slice rfl h))

private theorem src2030 : rows2030 = (r032000.drop 6).take 14 := by decide +kernel
theorem actual2030 (r : LabelGraph.Row) (hr : r ∈ rows2030) : r ∈ blockRows := by
  rw [src2030] at hr
  exact chunk32000 (mem_slice rfl hr)

private theorem src2031 : rows2031 = (r032000.drop 20).take 14 := by decide +kernel
theorem actual2031 (r : LabelGraph.Row) (hr : r ∈ rows2031) : r ∈ blockRows := by
  rw [src2031] at hr
  exact chunk32000 (mem_slice rfl hr)

private theorem src2032 : rows2032 = (r032000.drop 34).take 14 := by decide +kernel
theorem actual2032 (r : LabelGraph.Row) (hr : r ∈ rows2032) : r ∈ blockRows := by
  rw [src2032] at hr
  exact chunk32000 (mem_slice rfl hr)

private theorem src2033 : rows2033 = (r032000.drop 48).take 13 := by decide +kernel
theorem actual2033 (r : LabelGraph.Row) (hr : r ∈ rows2033) : r ∈ blockRows := by
  rw [src2033] at hr
  exact chunk32000 (mem_slice rfl hr)

private theorem src2034 : rows2034 = (r032000.drop 61).take 23 := by decide +kernel
theorem actual2034 (r : LabelGraph.Row) (hr : r ∈ rows2034) : r ∈ blockRows := by
  rw [src2034] at hr
  exact chunk32000 (mem_slice rfl hr)

private theorem src2035 : rows2035 = (r032000.drop 84).take 16 := by decide +kernel
theorem actual2035 (r : LabelGraph.Row) (hr : r ∈ rows2035) : r ∈ blockRows := by
  rw [src2035] at hr
  exact chunk32000 (mem_slice rfl hr)

private theorem src2036 : rows2036 = (r032000.drop 100).take 13 := by decide +kernel
theorem actual2036 (r : LabelGraph.Row) (hr : r ∈ rows2036) : r ∈ blockRows := by
  rw [src2036] at hr
  exact chunk32000 (mem_slice rfl hr)

private theorem src2037 : rows2037 = (r032000.drop 113).take 15 ++ (r032128.drop 0).take 8 := by decide +kernel
theorem actual2037 (r : LabelGraph.Row) (hr : r ∈ rows2037) : r ∈ blockRows := by
  rw [src2037] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk32000 (mem_slice rfl h)) (fun h => chunk32128 (mem_slice rfl h))

private theorem src2038 : rows2038 = (r032128.drop 8).take 16 := by decide +kernel
theorem actual2038 (r : LabelGraph.Row) (hr : r ∈ rows2038) : r ∈ blockRows := by
  rw [src2038] at hr
  exact chunk32128 (mem_slice rfl hr)

private theorem src2039 : rows2039 = (r032128.drop 24).take 13 := by decide +kernel
theorem actual2039 (r : LabelGraph.Row) (hr : r ∈ rows2039) : r ∈ blockRows := by
  rw [src2039] at hr
  exact chunk32128 (mem_slice rfl hr)

private theorem src2040 : rows2040 = (r032128.drop 37).take 23 := by decide +kernel
theorem actual2040 (r : LabelGraph.Row) (hr : r ∈ rows2040) : r ∈ blockRows := by
  rw [src2040] at hr
  exact chunk32128 (mem_slice rfl hr)

theorem refl1461 : ∀ r ∈ rows1461, ∃ q ∈ rows2040, MirrorRow r q :=
  reflectRow_reached rows1461 rows2040 (by decide +kernel)

theorem refl1462 : ∀ r ∈ rows1462, ∃ q ∈ rows2039, MirrorRow r q :=
  reflectRow_reached rows1462 rows2039 (by decide +kernel)

theorem refl1463 : ∀ r ∈ rows1463, ∃ q ∈ rows2038, MirrorRow r q :=
  reflectRow_reached rows1463 rows2038 (by decide +kernel)

theorem refl1464 : ∀ r ∈ rows1464, ∃ q ∈ rows2037, MirrorRow r q :=
  reflectRow_reached rows1464 rows2037 (by decide +kernel)

theorem refl1465 : ∀ r ∈ rows1465, ∃ q ∈ rows2036, MirrorRow r q :=
  reflectRow_reached rows1465 rows2036 (by decide +kernel)

theorem refl1466 : ∀ r ∈ rows1466, ∃ q ∈ rows2035, MirrorRow r q :=
  reflectRow_reached rows1466 rows2035 (by decide +kernel)

theorem refl1467 : ∀ r ∈ rows1467, ∃ q ∈ rows2034, MirrorRow r q :=
  reflectRow_reached rows1467 rows2034 (by decide +kernel)

theorem refl1468 : ∀ r ∈ rows1468, ∃ q ∈ rows2033, MirrorRow r q :=
  reflectRow_reached rows1468 rows2033 (by decide +kernel)

theorem refl1469 : ∀ r ∈ rows1469, ∃ q ∈ rows2032, MirrorRow r q :=
  reflectRow_reached rows1469 rows2032 (by decide +kernel)

theorem refl1470 : ∀ r ∈ rows1470, ∃ q ∈ rows2031, MirrorRow r q :=
  reflectRow_reached rows1470 rows2031 (by decide +kernel)

theorem refl1471 : ∀ r ∈ rows1471, ∃ q ∈ rows2030, MirrorRow r q :=
  reflectRow_reached rows1471 rows2030 (by decide +kernel)

theorem refl1472 : ∀ r ∈ rows1472, ∃ q ∈ rows2029, MirrorRow r q :=
  reflectRow_reached rows1472 rows2029 (by decide +kernel)

theorem refl1473 : ∀ r ∈ rows1473, ∃ q ∈ rows2028, MirrorRow r q :=
  reflectRow_reached rows1473 rows2028 (by decide +kernel)

theorem refl1474 : ∀ r ∈ rows1474, ∃ q ∈ rows2027, MirrorRow r q :=
  reflectRow_reached rows1474 rows2027 (by decide +kernel)

theorem refl1475 : ∀ r ∈ rows1475, ∃ q ∈ rows2026, MirrorRow r q :=
  reflectRow_reached rows1475 rows2026 (by decide +kernel)

theorem refl1476 : ∀ r ∈ rows1476, ∃ q ∈ rows2025, MirrorRow r q :=
  reflectRow_reached rows1476 rows2025 (by decide +kernel)

theorem refl1477 : ∀ r ∈ rows1477, ∃ q ∈ rows2024, MirrorRow r q :=
  reflectRow_reached rows1477 rows2024 (by decide +kernel)

theorem refl1478 : ∀ r ∈ rows1478, ∃ q ∈ rows2023, MirrorRow r q :=
  reflectRow_reached rows1478 rows2023 (by decide +kernel)

theorem refl1479 : ∀ r ∈ rows1479, ∃ q ∈ rows2022, MirrorRow r q :=
  reflectRow_reached rows1479 rows2022 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1461 : RangePair 1461 1462 :=
  onePair 1461 (pair_covered ret_all_complete scope ranks1461 linked (by decide +kernel) 1461 22 (by decide)
    rows1461 rows2040 actual1461 actual2040 refl1461 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1461))

private theorem pair1462 : RangePair 1462 1463 :=
  onePair 1462 (pair_covered ret_all_complete scope ranks1462 linked (by decide +kernel) 1462 22 (by decide)
    rows1462 rows2039 actual1462 actual2039 refl1462 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1462))

private theorem pair1463 : RangePair 1463 1464 :=
  onePair 1463 (pair_covered ret_all_complete scope ranks1463 linked (by decide +kernel) 1463 22 (by decide)
    rows1463 rows2038 actual1463 actual2038 refl1463 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1463))

private theorem pair1464 : RangePair 1464 1465 :=
  onePair 1464 (pair_covered ret_all_complete scope ranks1464 linked (by decide +kernel) 1464 22 (by decide)
    rows1464 rows2037 actual1464 actual2037 refl1464 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1464))

private theorem pair1465 : RangePair 1465 1466 :=
  onePair 1465 (pair_covered ret_all_complete scope ranks1465 linked (by decide +kernel) 1465 22 (by decide)
    rows1465 rows2036 actual1465 actual2036 refl1465 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1465))

private theorem pair1466 : RangePair 1466 1467 :=
  onePair 1466 (pair_covered ret_all_complete scope ranks1466 linked (by decide +kernel) 1466 22 (by decide)
    rows1466 rows2035 actual1466 actual2035 refl1466 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1466))

private theorem pair1467 : RangePair 1467 1468 :=
  onePair 1467 (pair_covered ret_all_complete scope ranks1467 linked (by decide +kernel) 1467 22 (by decide)
    rows1467 rows2034 actual1467 actual2034 refl1467 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1467))

private theorem pair1468 : RangePair 1468 1469 :=
  onePair 1468 (pair_covered ret_all_complete scope ranks1468 linked (by decide +kernel) 1468 22 (by decide)
    rows1468 rows2033 actual1468 actual2033 refl1468 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1468))

private theorem pair1469 : RangePair 1469 1470 :=
  onePair 1469 (pair_covered ret_all_complete scope ranks1469 linked (by decide +kernel) 1469 22 (by decide)
    rows1469 rows2032 actual1469 actual2032 refl1469 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1469))

private theorem pair1470 : RangePair 1470 1471 :=
  onePair 1470 (pair_covered ret_all_complete scope ranks1470 linked (by decide +kernel) 1470 22 (by decide)
    rows1470 rows2031 actual1470 actual2031 refl1470 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1470))

private theorem pair1471 : RangePair 1471 1472 :=
  onePair 1471 (pair_covered ret_all_complete scope ranks1471 linked (by decide +kernel) 1471 22 (by decide)
    rows1471 rows2030 actual1471 actual2030 refl1471 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1471))

private theorem pair1472 : RangePair 1472 1473 :=
  onePair 1472 (pair_covered ret_all_complete scope ranks1472 linked (by decide +kernel) 1472 22 (by decide)
    rows1472 rows2029 actual1472 actual2029 refl1472 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1472))

private theorem pair1473 : RangePair 1473 1474 :=
  onePair 1473 (pair_covered ret_all_complete scope ranks1473 linked (by decide +kernel) 1473 22 (by decide)
    rows1473 rows2028 actual1473 actual2028 refl1473 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1473))

private theorem pair1474 : RangePair 1474 1475 :=
  onePair 1474 (pair_covered ret_all_complete scope ranks1474 linked (by decide +kernel) 1474 22 (by decide)
    rows1474 rows2027 actual1474 actual2027 refl1474 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1474))

private theorem pair1475 : RangePair 1475 1476 :=
  onePair 1475 (pair_covered ret_all_complete scope ranks1475 linked (by decide +kernel) 1475 22 (by decide)
    rows1475 rows2026 actual1475 actual2026 refl1475 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1475))

private theorem pair1476 : RangePair 1476 1477 :=
  onePair 1476 (pair_covered ret_all_complete scope ranks1476 linked (by decide +kernel) 1476 22 (by decide)
    rows1476 rows2025 actual1476 actual2025 refl1476 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1476))

private theorem pair1477 : RangePair 1477 1478 :=
  onePair 1477 (pair_covered ret_all_complete scope ranks1477 linked (by decide +kernel) 1477 22 (by decide)
    rows1477 rows2024 actual1477 actual2024 refl1477 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1477))

private theorem pair1478 : RangePair 1478 1479 :=
  onePair 1478 (pair_covered ret_all_complete scope ranks1478 linked (by decide +kernel) 1478 22 (by decide)
    rows1478 rows2023 actual1478 actual2023 refl1478 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1478))

private theorem pair1479 : RangePair 1479 1480 :=
  onePair 1479 (pair_covered ret_all_complete scope ranks1479 linked (by decide +kernel) 1479 22 (by decide)
    rows1479 rows2022 actual1479 actual2022 refl1479 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1479))

theorem complete : RangePair 1461 1480 := 
  (joinPair (joinPair (joinPair (joinPair pair1461 pair1462) (joinPair pair1463 pair1464)) (joinPair (joinPair pair1465 pair1466) (joinPair pair1467 (joinPair pair1468 pair1469)))) (joinPair (joinPair (joinPair pair1470 pair1471) (joinPair pair1472 (joinPair pair1473 pair1474))) (joinPair (joinPair pair1475 pair1476) (joinPair pair1477 (joinPair pair1478 pair1479)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1461_1480
