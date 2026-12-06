import Zimin.F42.BlockCatalogue.UpperBlocks.B1363_1384.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1363_1384
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk22400 {r : LabelGraph.Row} (h : r ∈ r022400) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22528 {r : LabelGraph.Row} (h : r ∈ r022528) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22656 {r : LabelGraph.Row} (h : r ∈ r022656) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk33024 {r : LabelGraph.Row} (h : r ∈ r033024) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33152 {r : LabelGraph.Row} (h : r ∈ r033152) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33280 {r : LabelGraph.Row} (h : r ∈ r033280) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1363 : rows1363 = (r022400.drop 20).take 15 := by decide +kernel
theorem actual1363 (r : LabelGraph.Row) (hr : r ∈ rows1363) : r ∈ blockRows := by
  rw [src1363] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src1364 : rows1364 = (r022400.drop 35).take 10 := by decide +kernel
theorem actual1364 (r : LabelGraph.Row) (hr : r ∈ rows1364) : r ∈ blockRows := by
  rw [src1364] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src1365 : rows1365 = (r022400.drop 45).take 15 := by decide +kernel
theorem actual1365 (r : LabelGraph.Row) (hr : r ∈ rows1365) : r ∈ blockRows := by
  rw [src1365] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src1366 : rows1366 = (r022400.drop 60).take 15 := by decide +kernel
theorem actual1366 (r : LabelGraph.Row) (hr : r ∈ rows1366) : r ∈ blockRows := by
  rw [src1366] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src1367 : rows1367 = (r022400.drop 75).take 15 := by decide +kernel
theorem actual1367 (r : LabelGraph.Row) (hr : r ∈ rows1367) : r ∈ blockRows := by
  rw [src1367] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src1368 : rows1368 = (r022400.drop 90).take 15 := by decide +kernel
theorem actual1368 (r : LabelGraph.Row) (hr : r ∈ rows1368) : r ∈ blockRows := by
  rw [src1368] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src1369 : rows1369 = (r022400.drop 105).take 10 := by decide +kernel
theorem actual1369 (r : LabelGraph.Row) (hr : r ∈ rows1369) : r ∈ blockRows := by
  rw [src1369] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src1370 : rows1370 = (r022400.drop 115).take 13 ++ (r022528.drop 0).take 2 := by decide +kernel
theorem actual1370 (r : LabelGraph.Row) (hr : r ∈ rows1370) : r ∈ blockRows := by
  rw [src1370] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk22400 (mem_slice rfl h)) (fun h => chunk22528 (mem_slice rfl h))

private theorem src1371 : rows1371 = (r022528.drop 2).take 15 := by decide +kernel
theorem actual1371 (r : LabelGraph.Row) (hr : r ∈ rows1371) : r ∈ blockRows := by
  rw [src1371] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1372 : rows1372 = (r022528.drop 17).take 15 := by decide +kernel
theorem actual1372 (r : LabelGraph.Row) (hr : r ∈ rows1372) : r ∈ blockRows := by
  rw [src1372] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1373 : rows1373 = (r022528.drop 32).take 15 := by decide +kernel
theorem actual1373 (r : LabelGraph.Row) (hr : r ∈ rows1373) : r ∈ blockRows := by
  rw [src1373] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1374 : rows1374 = (r022528.drop 47).take 10 := by decide +kernel
theorem actual1374 (r : LabelGraph.Row) (hr : r ∈ rows1374) : r ∈ blockRows := by
  rw [src1374] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1375 : rows1375 = (r022528.drop 57).take 15 := by decide +kernel
theorem actual1375 (r : LabelGraph.Row) (hr : r ∈ rows1375) : r ∈ blockRows := by
  rw [src1375] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1376 : rows1376 = (r022528.drop 72).take 15 := by decide +kernel
theorem actual1376 (r : LabelGraph.Row) (hr : r ∈ rows1376) : r ∈ blockRows := by
  rw [src1376] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1377 : rows1377 = (r022528.drop 87).take 15 := by decide +kernel
theorem actual1377 (r : LabelGraph.Row) (hr : r ∈ rows1377) : r ∈ blockRows := by
  rw [src1377] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1378 : rows1378 = (r022528.drop 102).take 15 := by decide +kernel
theorem actual1378 (r : LabelGraph.Row) (hr : r ∈ rows1378) : r ∈ blockRows := by
  rw [src1378] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1379 : rows1379 = (r022528.drop 117).take 11 := by decide +kernel
theorem actual1379 (r : LabelGraph.Row) (hr : r ∈ rows1379) : r ∈ blockRows := by
  rw [src1379] at hr
  exact chunk22528 (mem_slice rfl hr)

private theorem src1380 : rows1380 = (r022656.drop 0).take 9 := by decide +kernel
theorem actual1380 (r : LabelGraph.Row) (hr : r ∈ rows1380) : r ∈ blockRows := by
  rw [src1380] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1381 : rows1381 = (r022656.drop 9).take 9 := by decide +kernel
theorem actual1381 (r : LabelGraph.Row) (hr : r ∈ rows1381) : r ∈ blockRows := by
  rw [src1381] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1382 : rows1382 = (r022656.drop 18).take 9 := by decide +kernel
theorem actual1382 (r : LabelGraph.Row) (hr : r ∈ rows1382) : r ∈ blockRows := by
  rw [src1382] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1383 : rows1383 = (r022656.drop 27).take 9 := by decide +kernel
theorem actual1383 (r : LabelGraph.Row) (hr : r ∈ rows1383) : r ∈ blockRows := by
  rw [src1383] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src2118 : rows2118 = (r033024.drop 98).take 9 := by decide +kernel
theorem actual2118 (r : LabelGraph.Row) (hr : r ∈ rows2118) : r ∈ blockRows := by
  rw [src2118] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2119 : rows2119 = (r033024.drop 107).take 9 := by decide +kernel
theorem actual2119 (r : LabelGraph.Row) (hr : r ∈ rows2119) : r ∈ blockRows := by
  rw [src2119] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2120 : rows2120 = (r033024.drop 116).take 9 := by decide +kernel
theorem actual2120 (r : LabelGraph.Row) (hr : r ∈ rows2120) : r ∈ blockRows := by
  rw [src2120] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2121 : rows2121 = (r033024.drop 125).take 3 ++ (r033152.drop 0).take 6 := by decide +kernel
theorem actual2121 (r : LabelGraph.Row) (hr : r ∈ rows2121) : r ∈ blockRows := by
  rw [src2121] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk33024 (mem_slice rfl h)) (fun h => chunk33152 (mem_slice rfl h))

private theorem src2122 : rows2122 = (r033152.drop 6).take 11 := by decide +kernel
theorem actual2122 (r : LabelGraph.Row) (hr : r ∈ rows2122) : r ∈ blockRows := by
  rw [src2122] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2123 : rows2123 = (r033152.drop 17).take 15 := by decide +kernel
theorem actual2123 (r : LabelGraph.Row) (hr : r ∈ rows2123) : r ∈ blockRows := by
  rw [src2123] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2124 : rows2124 = (r033152.drop 32).take 15 := by decide +kernel
theorem actual2124 (r : LabelGraph.Row) (hr : r ∈ rows2124) : r ∈ blockRows := by
  rw [src2124] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2125 : rows2125 = (r033152.drop 47).take 15 := by decide +kernel
theorem actual2125 (r : LabelGraph.Row) (hr : r ∈ rows2125) : r ∈ blockRows := by
  rw [src2125] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2126 : rows2126 = (r033152.drop 62).take 15 := by decide +kernel
theorem actual2126 (r : LabelGraph.Row) (hr : r ∈ rows2126) : r ∈ blockRows := by
  rw [src2126] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2127 : rows2127 = (r033152.drop 77).take 10 := by decide +kernel
theorem actual2127 (r : LabelGraph.Row) (hr : r ∈ rows2127) : r ∈ blockRows := by
  rw [src2127] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2128 : rows2128 = (r033152.drop 87).take 15 := by decide +kernel
theorem actual2128 (r : LabelGraph.Row) (hr : r ∈ rows2128) : r ∈ blockRows := by
  rw [src2128] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2129 : rows2129 = (r033152.drop 102).take 15 := by decide +kernel
theorem actual2129 (r : LabelGraph.Row) (hr : r ∈ rows2129) : r ∈ blockRows := by
  rw [src2129] at hr
  exact chunk33152 (mem_slice rfl hr)

private theorem src2130 : rows2130 = (r033152.drop 117).take 11 ++ (r033280.drop 0).take 4 := by decide +kernel
theorem actual2130 (r : LabelGraph.Row) (hr : r ∈ rows2130) : r ∈ blockRows := by
  rw [src2130] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk33152 (mem_slice rfl h)) (fun h => chunk33280 (mem_slice rfl h))

private theorem src2131 : rows2131 = (r033280.drop 4).take 15 := by decide +kernel
theorem actual2131 (r : LabelGraph.Row) (hr : r ∈ rows2131) : r ∈ blockRows := by
  rw [src2131] at hr
  exact chunk33280 (mem_slice rfl hr)

private theorem src2132 : rows2132 = (r033280.drop 19).take 10 := by decide +kernel
theorem actual2132 (r : LabelGraph.Row) (hr : r ∈ rows2132) : r ∈ blockRows := by
  rw [src2132] at hr
  exact chunk33280 (mem_slice rfl hr)

private theorem src2133 : rows2133 = (r033280.drop 29).take 15 := by decide +kernel
theorem actual2133 (r : LabelGraph.Row) (hr : r ∈ rows2133) : r ∈ blockRows := by
  rw [src2133] at hr
  exact chunk33280 (mem_slice rfl hr)

private theorem src2134 : rows2134 = (r033280.drop 44).take 15 := by decide +kernel
theorem actual2134 (r : LabelGraph.Row) (hr : r ∈ rows2134) : r ∈ blockRows := by
  rw [src2134] at hr
  exact chunk33280 (mem_slice rfl hr)

private theorem src2135 : rows2135 = (r033280.drop 59).take 15 := by decide +kernel
theorem actual2135 (r : LabelGraph.Row) (hr : r ∈ rows2135) : r ∈ blockRows := by
  rw [src2135] at hr
  exact chunk33280 (mem_slice rfl hr)

private theorem src2136 : rows2136 = (r033280.drop 74).take 15 := by decide +kernel
theorem actual2136 (r : LabelGraph.Row) (hr : r ∈ rows2136) : r ∈ blockRows := by
  rw [src2136] at hr
  exact chunk33280 (mem_slice rfl hr)

private theorem src2137 : rows2137 = (r033280.drop 89).take 10 := by decide +kernel
theorem actual2137 (r : LabelGraph.Row) (hr : r ∈ rows2137) : r ∈ blockRows := by
  rw [src2137] at hr
  exact chunk33280 (mem_slice rfl hr)

private theorem src2138 : rows2138 = (r033280.drop 99).take 15 := by decide +kernel
theorem actual2138 (r : LabelGraph.Row) (hr : r ∈ rows2138) : r ∈ blockRows := by
  rw [src2138] at hr
  exact chunk33280 (mem_slice rfl hr)

theorem refl1363 : ∀ r ∈ rows1363, ∃ q ∈ rows2138, MirrorRow r q :=
  reflectRow_reached rows1363 rows2138 (by decide +kernel)

theorem refl1364 : ∀ r ∈ rows1364, ∃ q ∈ rows2137, MirrorRow r q :=
  reflectRow_reached rows1364 rows2137 (by decide +kernel)

theorem refl1365 : ∀ r ∈ rows1365, ∃ q ∈ rows2136, MirrorRow r q :=
  reflectRow_reached rows1365 rows2136 (by decide +kernel)

theorem refl1366 : ∀ r ∈ rows1366, ∃ q ∈ rows2135, MirrorRow r q :=
  reflectRow_reached rows1366 rows2135 (by decide +kernel)

theorem refl1367 : ∀ r ∈ rows1367, ∃ q ∈ rows2134, MirrorRow r q :=
  reflectRow_reached rows1367 rows2134 (by decide +kernel)

theorem refl1368 : ∀ r ∈ rows1368, ∃ q ∈ rows2133, MirrorRow r q :=
  reflectRow_reached rows1368 rows2133 (by decide +kernel)

theorem refl1369 : ∀ r ∈ rows1369, ∃ q ∈ rows2132, MirrorRow r q :=
  reflectRow_reached rows1369 rows2132 (by decide +kernel)

theorem refl1370 : ∀ r ∈ rows1370, ∃ q ∈ rows2131, MirrorRow r q :=
  reflectRow_reached rows1370 rows2131 (by decide +kernel)

theorem refl1371 : ∀ r ∈ rows1371, ∃ q ∈ rows2130, MirrorRow r q :=
  reflectRow_reached rows1371 rows2130 (by decide +kernel)

theorem refl1372 : ∀ r ∈ rows1372, ∃ q ∈ rows2129, MirrorRow r q :=
  reflectRow_reached rows1372 rows2129 (by decide +kernel)

theorem refl1373 : ∀ r ∈ rows1373, ∃ q ∈ rows2128, MirrorRow r q :=
  reflectRow_reached rows1373 rows2128 (by decide +kernel)

theorem refl1374 : ∀ r ∈ rows1374, ∃ q ∈ rows2127, MirrorRow r q :=
  reflectRow_reached rows1374 rows2127 (by decide +kernel)

theorem refl1375 : ∀ r ∈ rows1375, ∃ q ∈ rows2126, MirrorRow r q :=
  reflectRow_reached rows1375 rows2126 (by decide +kernel)

theorem refl1376 : ∀ r ∈ rows1376, ∃ q ∈ rows2125, MirrorRow r q :=
  reflectRow_reached rows1376 rows2125 (by decide +kernel)

theorem refl1377 : ∀ r ∈ rows1377, ∃ q ∈ rows2124, MirrorRow r q :=
  reflectRow_reached rows1377 rows2124 (by decide +kernel)

theorem refl1378 : ∀ r ∈ rows1378, ∃ q ∈ rows2123, MirrorRow r q :=
  reflectRow_reached rows1378 rows2123 (by decide +kernel)

theorem refl1379 : ∀ r ∈ rows1379, ∃ q ∈ rows2122, MirrorRow r q :=
  reflectRow_reached rows1379 rows2122 (by decide +kernel)

theorem refl1380 : ∀ r ∈ rows1380, ∃ q ∈ rows2121, MirrorRow r q :=
  reflectRow_reached rows1380 rows2121 (by decide +kernel)

theorem refl1381 : ∀ r ∈ rows1381, ∃ q ∈ rows2120, MirrorRow r q :=
  reflectRow_reached rows1381 rows2120 (by decide +kernel)

theorem refl1382 : ∀ r ∈ rows1382, ∃ q ∈ rows2119, MirrorRow r q :=
  reflectRow_reached rows1382 rows2119 (by decide +kernel)

theorem refl1383 : ∀ r ∈ rows1383, ∃ q ∈ rows2118, MirrorRow r q :=
  reflectRow_reached rows1383 rows2118 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1363 : RangePair 1363 1364 :=
  onePair 1363 (pair_covered ret_all_complete scope ranks1363 linked (by decide +kernel) 1363 22 (by decide)
    rows1363 rows2138 actual1363 actual2138 refl1363 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1363))

private theorem pair1364 : RangePair 1364 1365 :=
  onePair 1364 (pair_covered ret_all_complete scope ranks1364 linked (by decide +kernel) 1364 22 (by decide)
    rows1364 rows2137 actual1364 actual2137 refl1364 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1364))

private theorem pair1365 : RangePair 1365 1366 :=
  onePair 1365 (pair_covered ret_all_complete scope ranks1365 linked (by decide +kernel) 1365 22 (by decide)
    rows1365 rows2136 actual1365 actual2136 refl1365 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1365))

private theorem pair1366 : RangePair 1366 1367 :=
  onePair 1366 (pair_covered ret_all_complete scope ranks1366 linked (by decide +kernel) 1366 22 (by decide)
    rows1366 rows2135 actual1366 actual2135 refl1366 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1366))

private theorem pair1367 : RangePair 1367 1368 :=
  onePair 1367 (pair_covered ret_all_complete scope ranks1367 linked (by decide +kernel) 1367 22 (by decide)
    rows1367 rows2134 actual1367 actual2134 refl1367 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1367))

private theorem pair1368 : RangePair 1368 1369 :=
  onePair 1368 (pair_covered ret_all_complete scope ranks1368 linked (by decide +kernel) 1368 22 (by decide)
    rows1368 rows2133 actual1368 actual2133 refl1368 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1368))

private theorem pair1369 : RangePair 1369 1370 :=
  onePair 1369 (pair_covered ret_all_complete scope ranks1369 linked (by decide +kernel) 1369 22 (by decide)
    rows1369 rows2132 actual1369 actual2132 refl1369 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1369))

private theorem pair1370 : RangePair 1370 1371 :=
  onePair 1370 (pair_covered ret_all_complete scope ranks1370 linked (by decide +kernel) 1370 22 (by decide)
    rows1370 rows2131 actual1370 actual2131 refl1370 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1370))

private theorem pair1371 : RangePair 1371 1372 :=
  onePair 1371 (pair_covered ret_all_complete scope ranks1371 linked (by decide +kernel) 1371 22 (by decide)
    rows1371 rows2130 actual1371 actual2130 refl1371 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1371))

private theorem pair1372 : RangePair 1372 1373 :=
  onePair 1372 (pair_covered ret_all_complete scope ranks1372 linked (by decide +kernel) 1372 22 (by decide)
    rows1372 rows2129 actual1372 actual2129 refl1372 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1372))

private theorem pair1373 : RangePair 1373 1374 :=
  onePair 1373 (pair_covered ret_all_complete scope ranks1373 linked (by decide +kernel) 1373 22 (by decide)
    rows1373 rows2128 actual1373 actual2128 refl1373 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1373))

private theorem pair1374 : RangePair 1374 1375 :=
  onePair 1374 (pair_covered ret_all_complete scope ranks1374 linked (by decide +kernel) 1374 22 (by decide)
    rows1374 rows2127 actual1374 actual2127 refl1374 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1374))

private theorem pair1375 : RangePair 1375 1376 :=
  onePair 1375 (pair_covered ret_all_complete scope ranks1375 linked (by decide +kernel) 1375 22 (by decide)
    rows1375 rows2126 actual1375 actual2126 refl1375 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1375))

private theorem pair1376 : RangePair 1376 1377 :=
  onePair 1376 (pair_covered ret_all_complete scope ranks1376 linked (by decide +kernel) 1376 22 (by decide)
    rows1376 rows2125 actual1376 actual2125 refl1376 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1376))

private theorem pair1377 : RangePair 1377 1378 :=
  onePair 1377 (pair_covered ret_all_complete scope ranks1377 linked (by decide +kernel) 1377 22 (by decide)
    rows1377 rows2124 actual1377 actual2124 refl1377 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1377))

private theorem pair1378 : RangePair 1378 1379 :=
  onePair 1378 (pair_covered ret_all_complete scope ranks1378 linked (by decide +kernel) 1378 22 (by decide)
    rows1378 rows2123 actual1378 actual2123 refl1378 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1378))

private theorem pair1379 : RangePair 1379 1380 :=
  onePair 1379 (pair_covered ret_all_complete scope ranks1379 linked (by decide +kernel) 1379 22 (by decide)
    rows1379 rows2122 actual1379 actual2122 refl1379 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1379))

private theorem pair1380 : RangePair 1380 1381 :=
  onePair 1380 (pair_covered ret_all_complete scope ranks1380 linked (by decide +kernel) 1380 22 (by decide)
    rows1380 rows2121 actual1380 actual2121 refl1380 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1380))

private theorem pair1381 : RangePair 1381 1382 :=
  onePair 1381 (pair_covered ret_all_complete scope ranks1381 linked (by decide +kernel) 1381 22 (by decide)
    rows1381 rows2120 actual1381 actual2120 refl1381 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1381))

private theorem pair1382 : RangePair 1382 1383 :=
  onePair 1382 (pair_covered ret_all_complete scope ranks1382 linked (by decide +kernel) 1382 22 (by decide)
    rows1382 rows2119 actual1382 actual2119 refl1382 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1382))

private theorem pair1383 : RangePair 1383 1384 :=
  onePair 1383 (pair_covered ret_all_complete scope ranks1383 linked (by decide +kernel) 1383 22 (by decide)
    rows1383 rows2118 actual1383 actual2118 refl1383 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1383))

theorem complete : RangePair 1363 1384 := 
  (joinPair (joinPair (joinPair (joinPair pair1363 pair1364) (joinPair pair1365 (joinPair pair1366 pair1367))) (joinPair (joinPair pair1368 pair1369) (joinPair pair1370 (joinPair pair1371 pair1372)))) (joinPair (joinPair (joinPair pair1373 pair1374) (joinPair pair1375 (joinPair pair1376 pair1377))) (joinPair (joinPair pair1378 (joinPair pair1379 pair1380)) (joinPair pair1381 (joinPair pair1382 pair1383)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1363_1384
