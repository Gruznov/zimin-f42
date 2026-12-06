import Zimin.F42.BlockCatalogue.UpperBlocks.B1349_1363.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1349_1363
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk22144 {r : LabelGraph.Row} (h : r ∈ r022144) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22272 {r : LabelGraph.Row} (h : r ∈ r022272) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk22400 {r : LabelGraph.Row} (h : r ∈ r022400) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk33280 {r : LabelGraph.Row} (h : r ∈ r033280) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33408 {r : LabelGraph.Row} (h : r ∈ r033408) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk33536 {r : LabelGraph.Row} (h : r ∈ r033536) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1349 : rows1349 = (r022144.drop 27).take 13 := by decide +kernel
theorem actual1349 (r : LabelGraph.Row) (hr : r ∈ rows1349) : r ∈ blockRows := by
  rw [src1349] at hr
  exact chunk22144 (mem_slice rfl hr)

private theorem src1350 : rows1350 = (r022144.drop 40).take 21 := by decide +kernel
theorem actual1350 (r : LabelGraph.Row) (hr : r ∈ rows1350) : r ∈ blockRows := by
  rw [src1350] at hr
  exact chunk22144 (mem_slice rfl hr)

private theorem src1351 : rows1351 = (r022144.drop 61).take 21 := by decide +kernel
theorem actual1351 (r : LabelGraph.Row) (hr : r ∈ rows1351) : r ∈ blockRows := by
  rw [src1351] at hr
  exact chunk22144 (mem_slice rfl hr)

private theorem src1352 : rows1352 = (r022144.drop 82).take 21 := by decide +kernel
theorem actual1352 (r : LabelGraph.Row) (hr : r ∈ rows1352) : r ∈ blockRows := by
  rw [src1352] at hr
  exact chunk22144 (mem_slice rfl hr)

private theorem src1353 : rows1353 = (r022144.drop 103).take 21 := by decide +kernel
theorem actual1353 (r : LabelGraph.Row) (hr : r ∈ rows1353) : r ∈ blockRows := by
  rw [src1353] at hr
  exact chunk22144 (mem_slice rfl hr)

private theorem src1354 : rows1354 = (r022144.drop 124).take 4 ++ (r022272.drop 0).take 9 := by decide +kernel
theorem actual1354 (r : LabelGraph.Row) (hr : r ∈ rows1354) : r ∈ blockRows := by
  rw [src1354] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk22144 (mem_slice rfl h)) (fun h => chunk22272 (mem_slice rfl h))

private theorem src1355 : rows1355 = (r022272.drop 9).take 21 := by decide +kernel
theorem actual1355 (r : LabelGraph.Row) (hr : r ∈ rows1355) : r ∈ blockRows := by
  rw [src1355] at hr
  exact chunk22272 (mem_slice rfl hr)

private theorem src1356 : rows1356 = (r022272.drop 30).take 21 := by decide +kernel
theorem actual1356 (r : LabelGraph.Row) (hr : r ∈ rows1356) : r ∈ blockRows := by
  rw [src1356] at hr
  exact chunk22272 (mem_slice rfl hr)

private theorem src1357 : rows1357 = (r022272.drop 51).take 21 := by decide +kernel
theorem actual1357 (r : LabelGraph.Row) (hr : r ∈ rows1357) : r ∈ blockRows := by
  rw [src1357] at hr
  exact chunk22272 (mem_slice rfl hr)

private theorem src1358 : rows1358 = (r022272.drop 72).take 21 := by decide +kernel
theorem actual1358 (r : LabelGraph.Row) (hr : r ∈ rows1358) : r ∈ blockRows := by
  rw [src1358] at hr
  exact chunk22272 (mem_slice rfl hr)

private theorem src1359 : rows1359 = (r022272.drop 93).take 10 := by decide +kernel
theorem actual1359 (r : LabelGraph.Row) (hr : r ∈ rows1359) : r ∈ blockRows := by
  rw [src1359] at hr
  exact chunk22272 (mem_slice rfl hr)

private theorem src1360 : rows1360 = (r022272.drop 103).take 15 := by decide +kernel
theorem actual1360 (r : LabelGraph.Row) (hr : r ∈ rows1360) : r ∈ blockRows := by
  rw [src1360] at hr
  exact chunk22272 (mem_slice rfl hr)

private theorem src1361 : rows1361 = (r022272.drop 118).take 10 ++ (r022400.drop 0).take 5 := by decide +kernel
theorem actual1361 (r : LabelGraph.Row) (hr : r ∈ rows1361) : r ∈ blockRows := by
  rw [src1361] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk22272 (mem_slice rfl h)) (fun h => chunk22400 (mem_slice rfl h))

private theorem src1362 : rows1362 = (r022400.drop 5).take 15 := by decide +kernel
theorem actual1362 (r : LabelGraph.Row) (hr : r ∈ rows1362) : r ∈ blockRows := by
  rw [src1362] at hr
  exact chunk22400 (mem_slice rfl hr)

private theorem src2139 : rows2139 = (r033280.drop 114).take 14 ++ (r033408.drop 0).take 1 := by decide +kernel
theorem actual2139 (r : LabelGraph.Row) (hr : r ∈ rows2139) : r ∈ blockRows := by
  rw [src2139] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk33280 (mem_slice rfl h)) (fun h => chunk33408 (mem_slice rfl h))

private theorem src2140 : rows2140 = (r033408.drop 1).take 15 := by decide +kernel
theorem actual2140 (r : LabelGraph.Row) (hr : r ∈ rows2140) : r ∈ blockRows := by
  rw [src2140] at hr
  exact chunk33408 (mem_slice rfl hr)

private theorem src2141 : rows2141 = (r033408.drop 16).take 15 := by decide +kernel
theorem actual2141 (r : LabelGraph.Row) (hr : r ∈ rows2141) : r ∈ blockRows := by
  rw [src2141] at hr
  exact chunk33408 (mem_slice rfl hr)

private theorem src2142 : rows2142 = (r033408.drop 31).take 10 := by decide +kernel
theorem actual2142 (r : LabelGraph.Row) (hr : r ∈ rows2142) : r ∈ blockRows := by
  rw [src2142] at hr
  exact chunk33408 (mem_slice rfl hr)

private theorem src2143 : rows2143 = (r033408.drop 41).take 21 := by decide +kernel
theorem actual2143 (r : LabelGraph.Row) (hr : r ∈ rows2143) : r ∈ blockRows := by
  rw [src2143] at hr
  exact chunk33408 (mem_slice rfl hr)

private theorem src2144 : rows2144 = (r033408.drop 62).take 21 := by decide +kernel
theorem actual2144 (r : LabelGraph.Row) (hr : r ∈ rows2144) : r ∈ blockRows := by
  rw [src2144] at hr
  exact chunk33408 (mem_slice rfl hr)

private theorem src2145 : rows2145 = (r033408.drop 83).take 21 := by decide +kernel
theorem actual2145 (r : LabelGraph.Row) (hr : r ∈ rows2145) : r ∈ blockRows := by
  rw [src2145] at hr
  exact chunk33408 (mem_slice rfl hr)

private theorem src2146 : rows2146 = (r033408.drop 104).take 21 := by decide +kernel
theorem actual2146 (r : LabelGraph.Row) (hr : r ∈ rows2146) : r ∈ blockRows := by
  rw [src2146] at hr
  exact chunk33408 (mem_slice rfl hr)

private theorem src2147 : rows2147 = (r033408.drop 125).take 3 ++ (r033536.drop 0).take 10 := by decide +kernel
theorem actual2147 (r : LabelGraph.Row) (hr : r ∈ rows2147) : r ∈ blockRows := by
  rw [src2147] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk33408 (mem_slice rfl h)) (fun h => chunk33536 (mem_slice rfl h))

private theorem src2148 : rows2148 = (r033536.drop 10).take 21 := by decide +kernel
theorem actual2148 (r : LabelGraph.Row) (hr : r ∈ rows2148) : r ∈ blockRows := by
  rw [src2148] at hr
  exact chunk33536 (mem_slice rfl hr)

private theorem src2149 : rows2149 = (r033536.drop 31).take 21 := by decide +kernel
theorem actual2149 (r : LabelGraph.Row) (hr : r ∈ rows2149) : r ∈ blockRows := by
  rw [src2149] at hr
  exact chunk33536 (mem_slice rfl hr)

private theorem src2150 : rows2150 = (r033536.drop 52).take 21 := by decide +kernel
theorem actual2150 (r : LabelGraph.Row) (hr : r ∈ rows2150) : r ∈ blockRows := by
  rw [src2150] at hr
  exact chunk33536 (mem_slice rfl hr)

private theorem src2151 : rows2151 = (r033536.drop 73).take 21 := by decide +kernel
theorem actual2151 (r : LabelGraph.Row) (hr : r ∈ rows2151) : r ∈ blockRows := by
  rw [src2151] at hr
  exact chunk33536 (mem_slice rfl hr)

private theorem src2152 : rows2152 = (r033536.drop 94).take 13 := by decide +kernel
theorem actual2152 (r : LabelGraph.Row) (hr : r ∈ rows2152) : r ∈ blockRows := by
  rw [src2152] at hr
  exact chunk33536 (mem_slice rfl hr)

theorem refl1349 : ∀ r ∈ rows1349, ∃ q ∈ rows2152, MirrorRow r q :=
  reflectRow_reached rows1349 rows2152 (by decide +kernel)

theorem refl1350 : ∀ r ∈ rows1350, ∃ q ∈ rows2151, MirrorRow r q :=
  reflectRow_reached rows1350 rows2151 (by decide +kernel)

theorem refl1351 : ∀ r ∈ rows1351, ∃ q ∈ rows2150, MirrorRow r q :=
  reflectRow_reached rows1351 rows2150 (by decide +kernel)

theorem refl1352 : ∀ r ∈ rows1352, ∃ q ∈ rows2149, MirrorRow r q :=
  reflectRow_reached rows1352 rows2149 (by decide +kernel)

theorem refl1353 : ∀ r ∈ rows1353, ∃ q ∈ rows2148, MirrorRow r q :=
  reflectRow_reached rows1353 rows2148 (by decide +kernel)

theorem refl1354 : ∀ r ∈ rows1354, ∃ q ∈ rows2147, MirrorRow r q :=
  reflectRow_reached rows1354 rows2147 (by decide +kernel)

theorem refl1355 : ∀ r ∈ rows1355, ∃ q ∈ rows2146, MirrorRow r q :=
  reflectRow_reached rows1355 rows2146 (by decide +kernel)

theorem refl1356 : ∀ r ∈ rows1356, ∃ q ∈ rows2145, MirrorRow r q :=
  reflectRow_reached rows1356 rows2145 (by decide +kernel)

theorem refl1357 : ∀ r ∈ rows1357, ∃ q ∈ rows2144, MirrorRow r q :=
  reflectRow_reached rows1357 rows2144 (by decide +kernel)

theorem refl1358 : ∀ r ∈ rows1358, ∃ q ∈ rows2143, MirrorRow r q :=
  reflectRow_reached rows1358 rows2143 (by decide +kernel)

theorem refl1359 : ∀ r ∈ rows1359, ∃ q ∈ rows2142, MirrorRow r q :=
  reflectRow_reached rows1359 rows2142 (by decide +kernel)

theorem refl1360 : ∀ r ∈ rows1360, ∃ q ∈ rows2141, MirrorRow r q :=
  reflectRow_reached rows1360 rows2141 (by decide +kernel)

theorem refl1361 : ∀ r ∈ rows1361, ∃ q ∈ rows2140, MirrorRow r q :=
  reflectRow_reached rows1361 rows2140 (by decide +kernel)

theorem refl1362 : ∀ r ∈ rows1362, ∃ q ∈ rows2139, MirrorRow r q :=
  reflectRow_reached rows1362 rows2139 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1349 : RangePair 1349 1350 :=
  onePair 1349 (pair_covered ret_all_complete scope ranks1349 linked (by decide +kernel) 1349 22 (by decide)
    rows1349 rows2152 actual1349 actual2152 refl1349 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1349))

private theorem pair1350 : RangePair 1350 1351 :=
  onePair 1350 (pair_covered ret_all_complete scope ranks1350 linked (by decide +kernel) 1350 22 (by decide)
    rows1350 rows2151 actual1350 actual2151 refl1350 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1350))

private theorem pair1351 : RangePair 1351 1352 :=
  onePair 1351 (pair_covered ret_all_complete scope ranks1351 linked (by decide +kernel) 1351 22 (by decide)
    rows1351 rows2150 actual1351 actual2150 refl1351 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1351))

private theorem pair1352 : RangePair 1352 1353 :=
  onePair 1352 (pair_covered ret_all_complete scope ranks1352 linked (by decide +kernel) 1352 22 (by decide)
    rows1352 rows2149 actual1352 actual2149 refl1352 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1352))

private theorem pair1353 : RangePair 1353 1354 :=
  onePair 1353 (pair_covered ret_all_complete scope ranks1353 linked (by decide +kernel) 1353 22 (by decide)
    rows1353 rows2148 actual1353 actual2148 refl1353 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1353))

private theorem pair1354 : RangePair 1354 1355 :=
  onePair 1354 (pair_covered ret_all_complete scope ranks1354 linked (by decide +kernel) 1354 22 (by decide)
    rows1354 rows2147 actual1354 actual2147 refl1354 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1354))

private theorem pair1355 : RangePair 1355 1356 :=
  onePair 1355 (pair_covered ret_all_complete scope ranks1355 linked (by decide +kernel) 1355 22 (by decide)
    rows1355 rows2146 actual1355 actual2146 refl1355 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1355))

private theorem pair1356 : RangePair 1356 1357 :=
  onePair 1356 (pair_covered ret_all_complete scope ranks1356 linked (by decide +kernel) 1356 22 (by decide)
    rows1356 rows2145 actual1356 actual2145 refl1356 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1356))

private theorem pair1357 : RangePair 1357 1358 :=
  onePair 1357 (pair_covered ret_all_complete scope ranks1357 linked (by decide +kernel) 1357 22 (by decide)
    rows1357 rows2144 actual1357 actual2144 refl1357 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1357))

private theorem pair1358 : RangePair 1358 1359 :=
  onePair 1358 (pair_covered ret_all_complete scope ranks1358 linked (by decide +kernel) 1358 22 (by decide)
    rows1358 rows2143 actual1358 actual2143 refl1358 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1358))

private theorem pair1359 : RangePair 1359 1360 :=
  onePair 1359 (pair_covered ret_all_complete scope ranks1359 linked (by decide +kernel) 1359 22 (by decide)
    rows1359 rows2142 actual1359 actual2142 refl1359 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1359))

private theorem pair1360 : RangePair 1360 1361 :=
  onePair 1360 (pair_covered ret_all_complete scope ranks1360 linked (by decide +kernel) 1360 22 (by decide)
    rows1360 rows2141 actual1360 actual2141 refl1360 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1360))

private theorem pair1361 : RangePair 1361 1362 :=
  onePair 1361 (pair_covered ret_all_complete scope ranks1361 linked (by decide +kernel) 1361 22 (by decide)
    rows1361 rows2140 actual1361 actual2140 refl1361 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1361))

private theorem pair1362 : RangePair 1362 1363 :=
  onePair 1362 (pair_covered ret_all_complete scope ranks1362 linked (by decide +kernel) 1362 22 (by decide)
    rows1362 rows2139 actual1362 actual2139 refl1362 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1362))

theorem complete : RangePair 1349 1363 := 
  (joinPair (joinPair (joinPair pair1349 (joinPair pair1350 pair1351)) (joinPair (joinPair pair1352 pair1353) (joinPair pair1354 pair1355))) (joinPair (joinPair pair1356 (joinPair pair1357 pair1358)) (joinPair (joinPair pair1359 pair1360) (joinPair pair1361 pair1362))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1349_1363
