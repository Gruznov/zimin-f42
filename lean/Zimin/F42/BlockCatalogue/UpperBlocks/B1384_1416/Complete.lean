import Zimin.F42.BlockCatalogue.UpperBlocks.B1384_1416.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1384_1416
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk22656 {r : LabelGraph.Row} (h : r ∈ r022656) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22784 {r : LabelGraph.Row} (h : r ∈ r022784) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22912 {r : LabelGraph.Row} (h : r ∈ r022912) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk32768 {r : LabelGraph.Row} (h : r ∈ r032768) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk32896 {r : LabelGraph.Row} (h : r ∈ r032896) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33024 {r : LabelGraph.Row} (h : r ∈ r033024) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1384 : rows1384 = (r022656.drop 36).take 9 := by decide +kernel
theorem actual1384 (r : LabelGraph.Row) (hr : r ∈ rows1384) : r ∈ blockRows := by
  rw [src1384] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1385 : rows1385 = (r022656.drop 45).take 9 := by decide +kernel
theorem actual1385 (r : LabelGraph.Row) (hr : r ∈ rows1385) : r ∈ blockRows := by
  rw [src1385] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1386 : rows1386 = (r022656.drop 54).take 9 := by decide +kernel
theorem actual1386 (r : LabelGraph.Row) (hr : r ∈ rows1386) : r ∈ blockRows := by
  rw [src1386] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1387 : rows1387 = (r022656.drop 63).take 9 := by decide +kernel
theorem actual1387 (r : LabelGraph.Row) (hr : r ∈ rows1387) : r ∈ blockRows := by
  rw [src1387] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1388 : rows1388 = (r022656.drop 72).take 9 := by decide +kernel
theorem actual1388 (r : LabelGraph.Row) (hr : r ∈ rows1388) : r ∈ blockRows := by
  rw [src1388] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1389 : rows1389 = (r022656.drop 81).take 9 := by decide +kernel
theorem actual1389 (r : LabelGraph.Row) (hr : r ∈ rows1389) : r ∈ blockRows := by
  rw [src1389] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1390 : rows1390 = (r022656.drop 90).take 9 := by decide +kernel
theorem actual1390 (r : LabelGraph.Row) (hr : r ∈ rows1390) : r ∈ blockRows := by
  rw [src1390] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1391 : rows1391 = (r022656.drop 99).take 9 := by decide +kernel
theorem actual1391 (r : LabelGraph.Row) (hr : r ∈ rows1391) : r ∈ blockRows := by
  rw [src1391] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1392 : rows1392 = (r022656.drop 108).take 9 := by decide +kernel
theorem actual1392 (r : LabelGraph.Row) (hr : r ∈ rows1392) : r ∈ blockRows := by
  rw [src1392] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1393 : rows1393 = (r022656.drop 117).take 9 := by decide +kernel
theorem actual1393 (r : LabelGraph.Row) (hr : r ∈ rows1393) : r ∈ blockRows := by
  rw [src1393] at hr
  exact chunk22656 (mem_slice rfl hr)

private theorem src1394 : rows1394 = (r022656.drop 126).take 2 ++ (r022784.drop 0).take 7 := by decide +kernel
theorem actual1394 (r : LabelGraph.Row) (hr : r ∈ rows1394) : r ∈ blockRows := by
  rw [src1394] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk22656 (mem_slice rfl h)) (fun h => chunk22784 (mem_slice rfl h))

private theorem src1395 : rows1395 = (r022784.drop 7).take 9 := by decide +kernel
theorem actual1395 (r : LabelGraph.Row) (hr : r ∈ rows1395) : r ∈ blockRows := by
  rw [src1395] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1396 : rows1396 = (r022784.drop 16).take 12 := by decide +kernel
theorem actual1396 (r : LabelGraph.Row) (hr : r ∈ rows1396) : r ∈ blockRows := by
  rw [src1396] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1397 : rows1397 = (r022784.drop 28).take 10 := by decide +kernel
theorem actual1397 (r : LabelGraph.Row) (hr : r ∈ rows1397) : r ∈ blockRows := by
  rw [src1397] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1398 : rows1398 = (r022784.drop 38).take 10 := by decide +kernel
theorem actual1398 (r : LabelGraph.Row) (hr : r ∈ rows1398) : r ∈ blockRows := by
  rw [src1398] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1399 : rows1399 = (r022784.drop 48).take 10 := by decide +kernel
theorem actual1399 (r : LabelGraph.Row) (hr : r ∈ rows1399) : r ∈ blockRows := by
  rw [src1399] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1400 : rows1400 = (r022784.drop 58).take 10 := by decide +kernel
theorem actual1400 (r : LabelGraph.Row) (hr : r ∈ rows1400) : r ∈ blockRows := by
  rw [src1400] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1401 : rows1401 = (r022784.drop 68).take 11 := by decide +kernel
theorem actual1401 (r : LabelGraph.Row) (hr : r ∈ rows1401) : r ∈ blockRows := by
  rw [src1401] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1402 : rows1402 = (r022784.drop 79).take 10 := by decide +kernel
theorem actual1402 (r : LabelGraph.Row) (hr : r ∈ rows1402) : r ∈ blockRows := by
  rw [src1402] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1403 : rows1403 = (r022784.drop 89).take 10 := by decide +kernel
theorem actual1403 (r : LabelGraph.Row) (hr : r ∈ rows1403) : r ∈ blockRows := by
  rw [src1403] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1404 : rows1404 = (r022784.drop 99).take 10 := by decide +kernel
theorem actual1404 (r : LabelGraph.Row) (hr : r ∈ rows1404) : r ∈ blockRows := by
  rw [src1404] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1405 : rows1405 = (r022784.drop 109).take 10 := by decide +kernel
theorem actual1405 (r : LabelGraph.Row) (hr : r ∈ rows1405) : r ∈ blockRows := by
  rw [src1405] at hr
  exact chunk22784 (mem_slice rfl hr)

private theorem src1406 : rows1406 = (r022784.drop 119).take 9 ++ (r022912.drop 0).take 2 := by decide +kernel
theorem actual1406 (r : LabelGraph.Row) (hr : r ∈ rows1406) : r ∈ blockRows := by
  rw [src1406] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk22784 (mem_slice rfl h)) (fun h => chunk22912 (mem_slice rfl h))

private theorem src1407 : rows1407 = (r022912.drop 2).take 10 := by decide +kernel
theorem actual1407 (r : LabelGraph.Row) (hr : r ∈ rows1407) : r ∈ blockRows := by
  rw [src1407] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1408 : rows1408 = (r022912.drop 12).take 10 := by decide +kernel
theorem actual1408 (r : LabelGraph.Row) (hr : r ∈ rows1408) : r ∈ blockRows := by
  rw [src1408] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1409 : rows1409 = (r022912.drop 22).take 10 := by decide +kernel
theorem actual1409 (r : LabelGraph.Row) (hr : r ∈ rows1409) : r ∈ blockRows := by
  rw [src1409] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1410 : rows1410 = (r022912.drop 32).take 10 := by decide +kernel
theorem actual1410 (r : LabelGraph.Row) (hr : r ∈ rows1410) : r ∈ blockRows := by
  rw [src1410] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1411 : rows1411 = (r022912.drop 42).take 11 := by decide +kernel
theorem actual1411 (r : LabelGraph.Row) (hr : r ∈ rows1411) : r ∈ blockRows := by
  rw [src1411] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1412 : rows1412 = (r022912.drop 53).take 10 := by decide +kernel
theorem actual1412 (r : LabelGraph.Row) (hr : r ∈ rows1412) : r ∈ blockRows := by
  rw [src1412] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1413 : rows1413 = (r022912.drop 63).take 10 := by decide +kernel
theorem actual1413 (r : LabelGraph.Row) (hr : r ∈ rows1413) : r ∈ blockRows := by
  rw [src1413] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1414 : rows1414 = (r022912.drop 73).take 10 := by decide +kernel
theorem actual1414 (r : LabelGraph.Row) (hr : r ∈ rows1414) : r ∈ blockRows := by
  rw [src1414] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src1415 : rows1415 = (r022912.drop 83).take 10 := by decide +kernel
theorem actual1415 (r : LabelGraph.Row) (hr : r ∈ rows1415) : r ∈ blockRows := by
  rw [src1415] at hr
  exact chunk22912 (mem_slice rfl hr)

private theorem src2086 : rows2086 = (r032768.drop 41).take 10 := by decide +kernel
theorem actual2086 (r : LabelGraph.Row) (hr : r ∈ rows2086) : r ∈ blockRows := by
  rw [src2086] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2087 : rows2087 = (r032768.drop 51).take 10 := by decide +kernel
theorem actual2087 (r : LabelGraph.Row) (hr : r ∈ rows2087) : r ∈ blockRows := by
  rw [src2087] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2088 : rows2088 = (r032768.drop 61).take 10 := by decide +kernel
theorem actual2088 (r : LabelGraph.Row) (hr : r ∈ rows2088) : r ∈ blockRows := by
  rw [src2088] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2089 : rows2089 = (r032768.drop 71).take 10 := by decide +kernel
theorem actual2089 (r : LabelGraph.Row) (hr : r ∈ rows2089) : r ∈ blockRows := by
  rw [src2089] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2090 : rows2090 = (r032768.drop 81).take 11 := by decide +kernel
theorem actual2090 (r : LabelGraph.Row) (hr : r ∈ rows2090) : r ∈ blockRows := by
  rw [src2090] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2091 : rows2091 = (r032768.drop 92).take 10 := by decide +kernel
theorem actual2091 (r : LabelGraph.Row) (hr : r ∈ rows2091) : r ∈ blockRows := by
  rw [src2091] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2092 : rows2092 = (r032768.drop 102).take 10 := by decide +kernel
theorem actual2092 (r : LabelGraph.Row) (hr : r ∈ rows2092) : r ∈ blockRows := by
  rw [src2092] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2093 : rows2093 = (r032768.drop 112).take 10 := by decide +kernel
theorem actual2093 (r : LabelGraph.Row) (hr : r ∈ rows2093) : r ∈ blockRows := by
  rw [src2093] at hr
  exact chunk32768 (mem_slice rfl hr)

private theorem src2094 : rows2094 = (r032768.drop 122).take 6 ++ (r032896.drop 0).take 4 := by decide +kernel
theorem actual2094 (r : LabelGraph.Row) (hr : r ∈ rows2094) : r ∈ blockRows := by
  rw [src2094] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk32768 (mem_slice rfl h)) (fun h => chunk32896 (mem_slice rfl h))

private theorem src2095 : rows2095 = (r032896.drop 4).take 11 := by decide +kernel
theorem actual2095 (r : LabelGraph.Row) (hr : r ∈ rows2095) : r ∈ blockRows := by
  rw [src2095] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2096 : rows2096 = (r032896.drop 15).take 10 := by decide +kernel
theorem actual2096 (r : LabelGraph.Row) (hr : r ∈ rows2096) : r ∈ blockRows := by
  rw [src2096] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2097 : rows2097 = (r032896.drop 25).take 10 := by decide +kernel
theorem actual2097 (r : LabelGraph.Row) (hr : r ∈ rows2097) : r ∈ blockRows := by
  rw [src2097] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2098 : rows2098 = (r032896.drop 35).take 10 := by decide +kernel
theorem actual2098 (r : LabelGraph.Row) (hr : r ∈ rows2098) : r ∈ blockRows := by
  rw [src2098] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2099 : rows2099 = (r032896.drop 45).take 10 := by decide +kernel
theorem actual2099 (r : LabelGraph.Row) (hr : r ∈ rows2099) : r ∈ blockRows := by
  rw [src2099] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2100 : rows2100 = (r032896.drop 55).take 11 := by decide +kernel
theorem actual2100 (r : LabelGraph.Row) (hr : r ∈ rows2100) : r ∈ blockRows := by
  rw [src2100] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2101 : rows2101 = (r032896.drop 66).take 10 := by decide +kernel
theorem actual2101 (r : LabelGraph.Row) (hr : r ∈ rows2101) : r ∈ blockRows := by
  rw [src2101] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2102 : rows2102 = (r032896.drop 76).take 10 := by decide +kernel
theorem actual2102 (r : LabelGraph.Row) (hr : r ∈ rows2102) : r ∈ blockRows := by
  rw [src2102] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2103 : rows2103 = (r032896.drop 86).take 10 := by decide +kernel
theorem actual2103 (r : LabelGraph.Row) (hr : r ∈ rows2103) : r ∈ blockRows := by
  rw [src2103] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2104 : rows2104 = (r032896.drop 96).take 10 := by decide +kernel
theorem actual2104 (r : LabelGraph.Row) (hr : r ∈ rows2104) : r ∈ blockRows := by
  rw [src2104] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2105 : rows2105 = (r032896.drop 106).take 12 := by decide +kernel
theorem actual2105 (r : LabelGraph.Row) (hr : r ∈ rows2105) : r ∈ blockRows := by
  rw [src2105] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2106 : rows2106 = (r032896.drop 118).take 9 := by decide +kernel
theorem actual2106 (r : LabelGraph.Row) (hr : r ∈ rows2106) : r ∈ blockRows := by
  rw [src2106] at hr
  exact chunk32896 (mem_slice rfl hr)

private theorem src2107 : rows2107 = (r032896.drop 127).take 1 ++ (r033024.drop 0).take 8 := by decide +kernel
theorem actual2107 (r : LabelGraph.Row) (hr : r ∈ rows2107) : r ∈ blockRows := by
  rw [src2107] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk32896 (mem_slice rfl h)) (fun h => chunk33024 (mem_slice rfl h))

private theorem src2108 : rows2108 = (r033024.drop 8).take 9 := by decide +kernel
theorem actual2108 (r : LabelGraph.Row) (hr : r ∈ rows2108) : r ∈ blockRows := by
  rw [src2108] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2109 : rows2109 = (r033024.drop 17).take 9 := by decide +kernel
theorem actual2109 (r : LabelGraph.Row) (hr : r ∈ rows2109) : r ∈ blockRows := by
  rw [src2109] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2110 : rows2110 = (r033024.drop 26).take 9 := by decide +kernel
theorem actual2110 (r : LabelGraph.Row) (hr : r ∈ rows2110) : r ∈ blockRows := by
  rw [src2110] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2111 : rows2111 = (r033024.drop 35).take 9 := by decide +kernel
theorem actual2111 (r : LabelGraph.Row) (hr : r ∈ rows2111) : r ∈ blockRows := by
  rw [src2111] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2112 : rows2112 = (r033024.drop 44).take 9 := by decide +kernel
theorem actual2112 (r : LabelGraph.Row) (hr : r ∈ rows2112) : r ∈ blockRows := by
  rw [src2112] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2113 : rows2113 = (r033024.drop 53).take 9 := by decide +kernel
theorem actual2113 (r : LabelGraph.Row) (hr : r ∈ rows2113) : r ∈ blockRows := by
  rw [src2113] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2114 : rows2114 = (r033024.drop 62).take 9 := by decide +kernel
theorem actual2114 (r : LabelGraph.Row) (hr : r ∈ rows2114) : r ∈ blockRows := by
  rw [src2114] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2115 : rows2115 = (r033024.drop 71).take 9 := by decide +kernel
theorem actual2115 (r : LabelGraph.Row) (hr : r ∈ rows2115) : r ∈ blockRows := by
  rw [src2115] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2116 : rows2116 = (r033024.drop 80).take 9 := by decide +kernel
theorem actual2116 (r : LabelGraph.Row) (hr : r ∈ rows2116) : r ∈ blockRows := by
  rw [src2116] at hr
  exact chunk33024 (mem_slice rfl hr)

private theorem src2117 : rows2117 = (r033024.drop 89).take 9 := by decide +kernel
theorem actual2117 (r : LabelGraph.Row) (hr : r ∈ rows2117) : r ∈ blockRows := by
  rw [src2117] at hr
  exact chunk33024 (mem_slice rfl hr)

theorem refl1384 : ∀ r ∈ rows1384, ∃ q ∈ rows2117, MirrorRow r q :=
  reflectRow_reached rows1384 rows2117 (by decide +kernel)

theorem refl1385 : ∀ r ∈ rows1385, ∃ q ∈ rows2116, MirrorRow r q :=
  reflectRow_reached rows1385 rows2116 (by decide +kernel)

theorem refl1386 : ∀ r ∈ rows1386, ∃ q ∈ rows2115, MirrorRow r q :=
  reflectRow_reached rows1386 rows2115 (by decide +kernel)

theorem refl1387 : ∀ r ∈ rows1387, ∃ q ∈ rows2114, MirrorRow r q :=
  reflectRow_reached rows1387 rows2114 (by decide +kernel)

theorem refl1388 : ∀ r ∈ rows1388, ∃ q ∈ rows2113, MirrorRow r q :=
  reflectRow_reached rows1388 rows2113 (by decide +kernel)

theorem refl1389 : ∀ r ∈ rows1389, ∃ q ∈ rows2112, MirrorRow r q :=
  reflectRow_reached rows1389 rows2112 (by decide +kernel)

theorem refl1390 : ∀ r ∈ rows1390, ∃ q ∈ rows2111, MirrorRow r q :=
  reflectRow_reached rows1390 rows2111 (by decide +kernel)

theorem refl1391 : ∀ r ∈ rows1391, ∃ q ∈ rows2110, MirrorRow r q :=
  reflectRow_reached rows1391 rows2110 (by decide +kernel)

theorem refl1392 : ∀ r ∈ rows1392, ∃ q ∈ rows2109, MirrorRow r q :=
  reflectRow_reached rows1392 rows2109 (by decide +kernel)

theorem refl1393 : ∀ r ∈ rows1393, ∃ q ∈ rows2108, MirrorRow r q :=
  reflectRow_reached rows1393 rows2108 (by decide +kernel)

theorem refl1394 : ∀ r ∈ rows1394, ∃ q ∈ rows2107, MirrorRow r q :=
  reflectRow_reached rows1394 rows2107 (by decide +kernel)

theorem refl1395 : ∀ r ∈ rows1395, ∃ q ∈ rows2106, MirrorRow r q :=
  reflectRow_reached rows1395 rows2106 (by decide +kernel)

theorem refl1396 : ∀ r ∈ rows1396, ∃ q ∈ rows2105, MirrorRow r q :=
  reflectRow_reached rows1396 rows2105 (by decide +kernel)

theorem refl1397 : ∀ r ∈ rows1397, ∃ q ∈ rows2104, MirrorRow r q :=
  reflectRow_reached rows1397 rows2104 (by decide +kernel)

theorem refl1398 : ∀ r ∈ rows1398, ∃ q ∈ rows2103, MirrorRow r q :=
  reflectRow_reached rows1398 rows2103 (by decide +kernel)

theorem refl1399 : ∀ r ∈ rows1399, ∃ q ∈ rows2102, MirrorRow r q :=
  reflectRow_reached rows1399 rows2102 (by decide +kernel)

theorem refl1400 : ∀ r ∈ rows1400, ∃ q ∈ rows2101, MirrorRow r q :=
  reflectRow_reached rows1400 rows2101 (by decide +kernel)

theorem refl1401 : ∀ r ∈ rows1401, ∃ q ∈ rows2100, MirrorRow r q :=
  reflectRow_reached rows1401 rows2100 (by decide +kernel)

theorem refl1402 : ∀ r ∈ rows1402, ∃ q ∈ rows2099, MirrorRow r q :=
  reflectRow_reached rows1402 rows2099 (by decide +kernel)

theorem refl1403 : ∀ r ∈ rows1403, ∃ q ∈ rows2098, MirrorRow r q :=
  reflectRow_reached rows1403 rows2098 (by decide +kernel)

theorem refl1404 : ∀ r ∈ rows1404, ∃ q ∈ rows2097, MirrorRow r q :=
  reflectRow_reached rows1404 rows2097 (by decide +kernel)

theorem refl1405 : ∀ r ∈ rows1405, ∃ q ∈ rows2096, MirrorRow r q :=
  reflectRow_reached rows1405 rows2096 (by decide +kernel)

theorem refl1406 : ∀ r ∈ rows1406, ∃ q ∈ rows2095, MirrorRow r q :=
  reflectRow_reached rows1406 rows2095 (by decide +kernel)

theorem refl1407 : ∀ r ∈ rows1407, ∃ q ∈ rows2094, MirrorRow r q :=
  reflectRow_reached rows1407 rows2094 (by decide +kernel)

theorem refl1408 : ∀ r ∈ rows1408, ∃ q ∈ rows2093, MirrorRow r q :=
  reflectRow_reached rows1408 rows2093 (by decide +kernel)

theorem refl1409 : ∀ r ∈ rows1409, ∃ q ∈ rows2092, MirrorRow r q :=
  reflectRow_reached rows1409 rows2092 (by decide +kernel)

theorem refl1410 : ∀ r ∈ rows1410, ∃ q ∈ rows2091, MirrorRow r q :=
  reflectRow_reached rows1410 rows2091 (by decide +kernel)

theorem refl1411 : ∀ r ∈ rows1411, ∃ q ∈ rows2090, MirrorRow r q :=
  reflectRow_reached rows1411 rows2090 (by decide +kernel)

theorem refl1412 : ∀ r ∈ rows1412, ∃ q ∈ rows2089, MirrorRow r q :=
  reflectRow_reached rows1412 rows2089 (by decide +kernel)

theorem refl1413 : ∀ r ∈ rows1413, ∃ q ∈ rows2088, MirrorRow r q :=
  reflectRow_reached rows1413 rows2088 (by decide +kernel)

theorem refl1414 : ∀ r ∈ rows1414, ∃ q ∈ rows2087, MirrorRow r q :=
  reflectRow_reached rows1414 rows2087 (by decide +kernel)

theorem refl1415 : ∀ r ∈ rows1415, ∃ q ∈ rows2086, MirrorRow r q :=
  reflectRow_reached rows1415 rows2086 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1384 : RangePair 1384 1385 :=
  onePair 1384 (pair_covered ret_all_complete scope ranks1384 linked (by decide +kernel) 1384 22 (by decide)
    rows1384 rows2117 actual1384 actual2117 refl1384 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1384))

private theorem pair1385 : RangePair 1385 1386 :=
  onePair 1385 (pair_covered ret_all_complete scope ranks1385 linked (by decide +kernel) 1385 22 (by decide)
    rows1385 rows2116 actual1385 actual2116 refl1385 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1385))

private theorem pair1386 : RangePair 1386 1387 :=
  onePair 1386 (pair_covered ret_all_complete scope ranks1386 linked (by decide +kernel) 1386 22 (by decide)
    rows1386 rows2115 actual1386 actual2115 refl1386 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1386))

private theorem pair1387 : RangePair 1387 1388 :=
  onePair 1387 (pair_covered ret_all_complete scope ranks1387 linked (by decide +kernel) 1387 22 (by decide)
    rows1387 rows2114 actual1387 actual2114 refl1387 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1387))

private theorem pair1388 : RangePair 1388 1389 :=
  onePair 1388 (pair_covered ret_all_complete scope ranks1388 linked (by decide +kernel) 1388 22 (by decide)
    rows1388 rows2113 actual1388 actual2113 refl1388 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1388))

private theorem pair1389 : RangePair 1389 1390 :=
  onePair 1389 (pair_covered ret_all_complete scope ranks1389 linked (by decide +kernel) 1389 22 (by decide)
    rows1389 rows2112 actual1389 actual2112 refl1389 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1389))

private theorem pair1390 : RangePair 1390 1391 :=
  onePair 1390 (pair_covered ret_all_complete scope ranks1390 linked (by decide +kernel) 1390 22 (by decide)
    rows1390 rows2111 actual1390 actual2111 refl1390 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1390))

private theorem pair1391 : RangePair 1391 1392 :=
  onePair 1391 (pair_covered ret_all_complete scope ranks1391 linked (by decide +kernel) 1391 22 (by decide)
    rows1391 rows2110 actual1391 actual2110 refl1391 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1391))

private theorem pair1392 : RangePair 1392 1393 :=
  onePair 1392 (pair_covered ret_all_complete scope ranks1392 linked (by decide +kernel) 1392 22 (by decide)
    rows1392 rows2109 actual1392 actual2109 refl1392 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1392))

private theorem pair1393 : RangePair 1393 1394 :=
  onePair 1393 (pair_covered ret_all_complete scope ranks1393 linked (by decide +kernel) 1393 22 (by decide)
    rows1393 rows2108 actual1393 actual2108 refl1393 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1393))

private theorem pair1394 : RangePair 1394 1395 :=
  onePair 1394 (pair_covered ret_all_complete scope ranks1394 linked (by decide +kernel) 1394 22 (by decide)
    rows1394 rows2107 actual1394 actual2107 refl1394 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1394))

private theorem pair1395 : RangePair 1395 1396 :=
  onePair 1395 (pair_covered ret_all_complete scope ranks1395 linked (by decide +kernel) 1395 22 (by decide)
    rows1395 rows2106 actual1395 actual2106 refl1395 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1395))

private theorem pair1396 : RangePair 1396 1397 :=
  onePair 1396 (pair_covered ret_all_complete scope ranks1396 linked (by decide +kernel) 1396 22 (by decide)
    rows1396 rows2105 actual1396 actual2105 refl1396 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1396))

private theorem pair1397 : RangePair 1397 1398 :=
  onePair 1397 (pair_covered ret_all_complete scope ranks1397 linked (by decide +kernel) 1397 22 (by decide)
    rows1397 rows2104 actual1397 actual2104 refl1397 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1397))

private theorem pair1398 : RangePair 1398 1399 :=
  onePair 1398 (pair_covered ret_all_complete scope ranks1398 linked (by decide +kernel) 1398 22 (by decide)
    rows1398 rows2103 actual1398 actual2103 refl1398 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1398))

private theorem pair1399 : RangePair 1399 1400 :=
  onePair 1399 (pair_covered ret_all_complete scope ranks1399 linked (by decide +kernel) 1399 22 (by decide)
    rows1399 rows2102 actual1399 actual2102 refl1399 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1399))

private theorem pair1400 : RangePair 1400 1401 :=
  onePair 1400 (pair_covered ret_all_complete scope ranks1400 linked (by decide +kernel) 1400 22 (by decide)
    rows1400 rows2101 actual1400 actual2101 refl1400 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1400))

private theorem pair1401 : RangePair 1401 1402 :=
  onePair 1401 (pair_covered ret_all_complete scope ranks1401 linked (by decide +kernel) 1401 22 (by decide)
    rows1401 rows2100 actual1401 actual2100 refl1401 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1401))

private theorem pair1402 : RangePair 1402 1403 :=
  onePair 1402 (pair_covered ret_all_complete scope ranks1402 linked (by decide +kernel) 1402 22 (by decide)
    rows1402 rows2099 actual1402 actual2099 refl1402 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1402))

private theorem pair1403 : RangePair 1403 1404 :=
  onePair 1403 (pair_covered ret_all_complete scope ranks1403 linked (by decide +kernel) 1403 22 (by decide)
    rows1403 rows2098 actual1403 actual2098 refl1403 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1403))

private theorem pair1404 : RangePair 1404 1405 :=
  onePair 1404 (pair_covered ret_all_complete scope ranks1404 linked (by decide +kernel) 1404 22 (by decide)
    rows1404 rows2097 actual1404 actual2097 refl1404 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1404))

private theorem pair1405 : RangePair 1405 1406 :=
  onePair 1405 (pair_covered ret_all_complete scope ranks1405 linked (by decide +kernel) 1405 22 (by decide)
    rows1405 rows2096 actual1405 actual2096 refl1405 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1405))

private theorem pair1406 : RangePair 1406 1407 :=
  onePair 1406 (pair_covered ret_all_complete scope ranks1406 linked (by decide +kernel) 1406 22 (by decide)
    rows1406 rows2095 actual1406 actual2095 refl1406 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1406))

private theorem pair1407 : RangePair 1407 1408 :=
  onePair 1407 (pair_covered ret_all_complete scope ranks1407 linked (by decide +kernel) 1407 22 (by decide)
    rows1407 rows2094 actual1407 actual2094 refl1407 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1407))

private theorem pair1408 : RangePair 1408 1409 :=
  onePair 1408 (pair_covered ret_all_complete scope ranks1408 linked (by decide +kernel) 1408 22 (by decide)
    rows1408 rows2093 actual1408 actual2093 refl1408 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1408))

private theorem pair1409 : RangePair 1409 1410 :=
  onePair 1409 (pair_covered ret_all_complete scope ranks1409 linked (by decide +kernel) 1409 22 (by decide)
    rows1409 rows2092 actual1409 actual2092 refl1409 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1409))

private theorem pair1410 : RangePair 1410 1411 :=
  onePair 1410 (pair_covered ret_all_complete scope ranks1410 linked (by decide +kernel) 1410 22 (by decide)
    rows1410 rows2091 actual1410 actual2091 refl1410 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1410))

private theorem pair1411 : RangePair 1411 1412 :=
  onePair 1411 (pair_covered ret_all_complete scope ranks1411 linked (by decide +kernel) 1411 22 (by decide)
    rows1411 rows2090 actual1411 actual2090 refl1411 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1411))

private theorem pair1412 : RangePair 1412 1413 :=
  onePair 1412 (pair_covered ret_all_complete scope ranks1412 linked (by decide +kernel) 1412 22 (by decide)
    rows1412 rows2089 actual1412 actual2089 refl1412 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1412))

private theorem pair1413 : RangePair 1413 1414 :=
  onePair 1413 (pair_covered ret_all_complete scope ranks1413 linked (by decide +kernel) 1413 22 (by decide)
    rows1413 rows2088 actual1413 actual2088 refl1413 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1413))

private theorem pair1414 : RangePair 1414 1415 :=
  onePair 1414 (pair_covered ret_all_complete scope ranks1414 linked (by decide +kernel) 1414 22 (by decide)
    rows1414 rows2087 actual1414 actual2087 refl1414 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1414))

private theorem pair1415 : RangePair 1415 1416 :=
  onePair 1415 (pair_covered ret_all_complete scope ranks1415 linked (by decide +kernel) 1415 22 (by decide)
    rows1415 rows2086 actual1415 actual2086 refl1415 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1415))

theorem complete : RangePair 1384 1416 := 
  (joinPair (joinPair (joinPair (joinPair (joinPair pair1384 pair1385) (joinPair pair1386 pair1387)) (joinPair (joinPair pair1388 pair1389) (joinPair pair1390 pair1391))) (joinPair (joinPair (joinPair pair1392 pair1393) (joinPair pair1394 pair1395)) (joinPair (joinPair pair1396 pair1397) (joinPair pair1398 pair1399)))) (joinPair (joinPair (joinPair (joinPair pair1400 pair1401) (joinPair pair1402 pair1403)) (joinPair (joinPair pair1404 pair1405) (joinPair pair1406 pair1407))) (joinPair (joinPair (joinPair pair1408 pair1409) (joinPair pair1410 pair1411)) (joinPair (joinPair pair1412 pair1413) (joinPair pair1414 pair1415)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1384_1416
