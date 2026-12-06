import Zimin.F42.BlockCatalogue.UpperBlocks.B1312_1333.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1312_1333
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk21504 {r : LabelGraph.Row} (h : r ∈ r021504) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk21632 {r : LabelGraph.Row} (h : r ∈ r021632) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk21760 {r : LabelGraph.Row} (h : r ∈ r021760) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk21888 {r : LabelGraph.Row} (h : r ∈ r021888) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk33920 {r : LabelGraph.Row} (h : r ∈ r033920) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34048 {r : LabelGraph.Row} (h : r ∈ r034048) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34176 {r : LabelGraph.Row} (h : r ∈ r034176) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1312 : rows1312 = (r021504.drop 85).take 18 := by decide +kernel
theorem actual1312 (r : LabelGraph.Row) (hr : r ∈ rows1312) : r ∈ blockRows := by
  rw [src1312] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src1313 : rows1313 = (r021504.drop 103).take 15 := by decide +kernel
theorem actual1313 (r : LabelGraph.Row) (hr : r ∈ rows1313) : r ∈ blockRows := by
  rw [src1313] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src1314 : rows1314 = (r021504.drop 118).take 10 ++ (r021632.drop 0).take 2 := by decide +kernel
theorem actual1314 (r : LabelGraph.Row) (hr : r ∈ rows1314) : r ∈ blockRows := by
  rw [src1314] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk21504 (mem_slice rfl h)) (fun h => chunk21632 (mem_slice rfl h))

private theorem src1315 : rows1315 = (r021632.drop 2).take 18 := by decide +kernel
theorem actual1315 (r : LabelGraph.Row) (hr : r ∈ rows1315) : r ∈ blockRows := by
  rw [src1315] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1316 : rows1316 = (r021632.drop 20).take 15 := by decide +kernel
theorem actual1316 (r : LabelGraph.Row) (hr : r ∈ rows1316) : r ∈ blockRows := by
  rw [src1316] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1317 : rows1317 = (r021632.drop 35).take 11 := by decide +kernel
theorem actual1317 (r : LabelGraph.Row) (hr : r ∈ rows1317) : r ∈ blockRows := by
  rw [src1317] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1318 : rows1318 = (r021632.drop 46).take 15 := by decide +kernel
theorem actual1318 (r : LabelGraph.Row) (hr : r ∈ rows1318) : r ∈ blockRows := by
  rw [src1318] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1319 : rows1319 = (r021632.drop 61).take 15 := by decide +kernel
theorem actual1319 (r : LabelGraph.Row) (hr : r ∈ rows1319) : r ∈ blockRows := by
  rw [src1319] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1320 : rows1320 = (r021632.drop 76).take 11 := by decide +kernel
theorem actual1320 (r : LabelGraph.Row) (hr : r ∈ rows1320) : r ∈ blockRows := by
  rw [src1320] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1321 : rows1321 = (r021632.drop 87).take 12 := by decide +kernel
theorem actual1321 (r : LabelGraph.Row) (hr : r ∈ rows1321) : r ∈ blockRows := by
  rw [src1321] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1322 : rows1322 = (r021632.drop 99).take 18 := by decide +kernel
theorem actual1322 (r : LabelGraph.Row) (hr : r ∈ rows1322) : r ∈ blockRows := by
  rw [src1322] at hr
  exact chunk21632 (mem_slice rfl hr)

private theorem src1323 : rows1323 = (r021632.drop 117).take 11 ++ (r021760.drop 0).take 4 := by decide +kernel
theorem actual1323 (r : LabelGraph.Row) (hr : r ∈ rows1323) : r ∈ blockRows := by
  rw [src1323] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk21632 (mem_slice rfl h)) (fun h => chunk21760 (mem_slice rfl h))

private theorem src1324 : rows1324 = (r021760.drop 4).take 12 := by decide +kernel
theorem actual1324 (r : LabelGraph.Row) (hr : r ∈ rows1324) : r ∈ blockRows := by
  rw [src1324] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1325 : rows1325 = (r021760.drop 16).take 18 := by decide +kernel
theorem actual1325 (r : LabelGraph.Row) (hr : r ∈ rows1325) : r ∈ blockRows := by
  rw [src1325] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1326 : rows1326 = (r021760.drop 34).take 15 := by decide +kernel
theorem actual1326 (r : LabelGraph.Row) (hr : r ∈ rows1326) : r ∈ blockRows := by
  rw [src1326] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1327 : rows1327 = (r021760.drop 49).take 11 := by decide +kernel
theorem actual1327 (r : LabelGraph.Row) (hr : r ∈ rows1327) : r ∈ blockRows := by
  rw [src1327] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1328 : rows1328 = (r021760.drop 60).take 15 := by decide +kernel
theorem actual1328 (r : LabelGraph.Row) (hr : r ∈ rows1328) : r ∈ blockRows := by
  rw [src1328] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1329 : rows1329 = (r021760.drop 75).take 15 := by decide +kernel
theorem actual1329 (r : LabelGraph.Row) (hr : r ∈ rows1329) : r ∈ blockRows := by
  rw [src1329] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1330 : rows1330 = (r021760.drop 90).take 11 := by decide +kernel
theorem actual1330 (r : LabelGraph.Row) (hr : r ∈ rows1330) : r ∈ blockRows := by
  rw [src1330] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1331 : rows1331 = (r021760.drop 101).take 12 := by decide +kernel
theorem actual1331 (r : LabelGraph.Row) (hr : r ∈ rows1331) : r ∈ blockRows := by
  rw [src1331] at hr
  exact chunk21760 (mem_slice rfl hr)

private theorem src1332 : rows1332 = (r021760.drop 113).take 15 ++ (r021888.drop 0).take 3 := by decide +kernel
theorem actual1332 (r : LabelGraph.Row) (hr : r ∈ rows1332) : r ∈ blockRows := by
  rw [src1332] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk21760 (mem_slice rfl h)) (fun h => chunk21888 (mem_slice rfl h))

private theorem src2169 : rows2169 = (r033920.drop 3).take 18 := by decide +kernel
theorem actual2169 (r : LabelGraph.Row) (hr : r ∈ rows2169) : r ∈ blockRows := by
  rw [src2169] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2170 : rows2170 = (r033920.drop 21).take 12 := by decide +kernel
theorem actual2170 (r : LabelGraph.Row) (hr : r ∈ rows2170) : r ∈ blockRows := by
  rw [src2170] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2171 : rows2171 = (r033920.drop 33).take 11 := by decide +kernel
theorem actual2171 (r : LabelGraph.Row) (hr : r ∈ rows2171) : r ∈ blockRows := by
  rw [src2171] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2172 : rows2172 = (r033920.drop 44).take 15 := by decide +kernel
theorem actual2172 (r : LabelGraph.Row) (hr : r ∈ rows2172) : r ∈ blockRows := by
  rw [src2172] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2173 : rows2173 = (r033920.drop 59).take 15 := by decide +kernel
theorem actual2173 (r : LabelGraph.Row) (hr : r ∈ rows2173) : r ∈ blockRows := by
  rw [src2173] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2174 : rows2174 = (r033920.drop 74).take 11 := by decide +kernel
theorem actual2174 (r : LabelGraph.Row) (hr : r ∈ rows2174) : r ∈ blockRows := by
  rw [src2174] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2175 : rows2175 = (r033920.drop 85).take 15 := by decide +kernel
theorem actual2175 (r : LabelGraph.Row) (hr : r ∈ rows2175) : r ∈ blockRows := by
  rw [src2175] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2176 : rows2176 = (r033920.drop 100).take 18 := by decide +kernel
theorem actual2176 (r : LabelGraph.Row) (hr : r ∈ rows2176) : r ∈ blockRows := by
  rw [src2176] at hr
  exact chunk33920 (mem_slice rfl hr)

private theorem src2177 : rows2177 = (r033920.drop 118).take 10 ++ (r034048.drop 0).take 2 := by decide +kernel
theorem actual2177 (r : LabelGraph.Row) (hr : r ∈ rows2177) : r ∈ blockRows := by
  rw [src2177] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk33920 (mem_slice rfl h)) (fun h => chunk34048 (mem_slice rfl h))

private theorem src2178 : rows2178 = (r034048.drop 2).take 15 := by decide +kernel
theorem actual2178 (r : LabelGraph.Row) (hr : r ∈ rows2178) : r ∈ blockRows := by
  rw [src2178] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2179 : rows2179 = (r034048.drop 17).take 18 := by decide +kernel
theorem actual2179 (r : LabelGraph.Row) (hr : r ∈ rows2179) : r ∈ blockRows := by
  rw [src2179] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2180 : rows2180 = (r034048.drop 35).take 12 := by decide +kernel
theorem actual2180 (r : LabelGraph.Row) (hr : r ∈ rows2180) : r ∈ blockRows := by
  rw [src2180] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2181 : rows2181 = (r034048.drop 47).take 11 := by decide +kernel
theorem actual2181 (r : LabelGraph.Row) (hr : r ∈ rows2181) : r ∈ blockRows := by
  rw [src2181] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2182 : rows2182 = (r034048.drop 58).take 15 := by decide +kernel
theorem actual2182 (r : LabelGraph.Row) (hr : r ∈ rows2182) : r ∈ blockRows := by
  rw [src2182] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2183 : rows2183 = (r034048.drop 73).take 15 := by decide +kernel
theorem actual2183 (r : LabelGraph.Row) (hr : r ∈ rows2183) : r ∈ blockRows := by
  rw [src2183] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2184 : rows2184 = (r034048.drop 88).take 11 := by decide +kernel
theorem actual2184 (r : LabelGraph.Row) (hr : r ∈ rows2184) : r ∈ blockRows := by
  rw [src2184] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2185 : rows2185 = (r034048.drop 99).take 15 := by decide +kernel
theorem actual2185 (r : LabelGraph.Row) (hr : r ∈ rows2185) : r ∈ blockRows := by
  rw [src2185] at hr
  exact chunk34048 (mem_slice rfl hr)

private theorem src2186 : rows2186 = (r034048.drop 114).take 14 ++ (r034176.drop 0).take 4 := by decide +kernel
theorem actual2186 (r : LabelGraph.Row) (hr : r ∈ rows2186) : r ∈ blockRows := by
  rw [src2186] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk34048 (mem_slice rfl h)) (fun h => chunk34176 (mem_slice rfl h))

private theorem src2187 : rows2187 = (r034176.drop 4).take 12 := by decide +kernel
theorem actual2187 (r : LabelGraph.Row) (hr : r ∈ rows2187) : r ∈ blockRows := by
  rw [src2187] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2188 : rows2188 = (r034176.drop 16).take 15 := by decide +kernel
theorem actual2188 (r : LabelGraph.Row) (hr : r ∈ rows2188) : r ∈ blockRows := by
  rw [src2188] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2189 : rows2189 = (r034176.drop 31).take 18 := by decide +kernel
theorem actual2189 (r : LabelGraph.Row) (hr : r ∈ rows2189) : r ∈ blockRows := by
  rw [src2189] at hr
  exact chunk34176 (mem_slice rfl hr)

theorem refl1312 : ∀ r ∈ rows1312, ∃ q ∈ rows2189, MirrorRow r q :=
  reflectRow_reached rows1312 rows2189 (by decide +kernel)

theorem refl1313 : ∀ r ∈ rows1313, ∃ q ∈ rows2188, MirrorRow r q :=
  reflectRow_reached rows1313 rows2188 (by decide +kernel)

theorem refl1314 : ∀ r ∈ rows1314, ∃ q ∈ rows2187, MirrorRow r q :=
  reflectRow_reached rows1314 rows2187 (by decide +kernel)

theorem refl1315 : ∀ r ∈ rows1315, ∃ q ∈ rows2186, MirrorRow r q :=
  reflectRow_reached rows1315 rows2186 (by decide +kernel)

theorem refl1316 : ∀ r ∈ rows1316, ∃ q ∈ rows2185, MirrorRow r q :=
  reflectRow_reached rows1316 rows2185 (by decide +kernel)

theorem refl1317 : ∀ r ∈ rows1317, ∃ q ∈ rows2184, MirrorRow r q :=
  reflectRow_reached rows1317 rows2184 (by decide +kernel)

theorem refl1318 : ∀ r ∈ rows1318, ∃ q ∈ rows2183, MirrorRow r q :=
  reflectRow_reached rows1318 rows2183 (by decide +kernel)

theorem refl1319 : ∀ r ∈ rows1319, ∃ q ∈ rows2182, MirrorRow r q :=
  reflectRow_reached rows1319 rows2182 (by decide +kernel)

theorem refl1320 : ∀ r ∈ rows1320, ∃ q ∈ rows2181, MirrorRow r q :=
  reflectRow_reached rows1320 rows2181 (by decide +kernel)

theorem refl1321 : ∀ r ∈ rows1321, ∃ q ∈ rows2180, MirrorRow r q :=
  reflectRow_reached rows1321 rows2180 (by decide +kernel)

theorem refl1322 : ∀ r ∈ rows1322, ∃ q ∈ rows2179, MirrorRow r q :=
  reflectRow_reached rows1322 rows2179 (by decide +kernel)

theorem refl1323 : ∀ r ∈ rows1323, ∃ q ∈ rows2178, MirrorRow r q :=
  reflectRow_reached rows1323 rows2178 (by decide +kernel)

theorem refl1324 : ∀ r ∈ rows1324, ∃ q ∈ rows2177, MirrorRow r q :=
  reflectRow_reached rows1324 rows2177 (by decide +kernel)

theorem refl1325 : ∀ r ∈ rows1325, ∃ q ∈ rows2176, MirrorRow r q :=
  reflectRow_reached rows1325 rows2176 (by decide +kernel)

theorem refl1326 : ∀ r ∈ rows1326, ∃ q ∈ rows2175, MirrorRow r q :=
  reflectRow_reached rows1326 rows2175 (by decide +kernel)

theorem refl1327 : ∀ r ∈ rows1327, ∃ q ∈ rows2174, MirrorRow r q :=
  reflectRow_reached rows1327 rows2174 (by decide +kernel)

theorem refl1328 : ∀ r ∈ rows1328, ∃ q ∈ rows2173, MirrorRow r q :=
  reflectRow_reached rows1328 rows2173 (by decide +kernel)

theorem refl1329 : ∀ r ∈ rows1329, ∃ q ∈ rows2172, MirrorRow r q :=
  reflectRow_reached rows1329 rows2172 (by decide +kernel)

theorem refl1330 : ∀ r ∈ rows1330, ∃ q ∈ rows2171, MirrorRow r q :=
  reflectRow_reached rows1330 rows2171 (by decide +kernel)

theorem refl1331 : ∀ r ∈ rows1331, ∃ q ∈ rows2170, MirrorRow r q :=
  reflectRow_reached rows1331 rows2170 (by decide +kernel)

theorem refl1332 : ∀ r ∈ rows1332, ∃ q ∈ rows2169, MirrorRow r q :=
  reflectRow_reached rows1332 rows2169 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1312 : RangePair 1312 1313 :=
  onePair 1312 (pair_covered ret_all_complete scope ranks1312 linked (by decide +kernel) 1312 22 (by decide)
    rows1312 rows2189 actual1312 actual2189 refl1312 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1312))

private theorem pair1313 : RangePair 1313 1314 :=
  onePair 1313 (pair_covered ret_all_complete scope ranks1313 linked (by decide +kernel) 1313 22 (by decide)
    rows1313 rows2188 actual1313 actual2188 refl1313 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1313))

private theorem pair1314 : RangePair 1314 1315 :=
  onePair 1314 (pair_covered ret_all_complete scope ranks1314 linked (by decide +kernel) 1314 22 (by decide)
    rows1314 rows2187 actual1314 actual2187 refl1314 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1314))

private theorem pair1315 : RangePair 1315 1316 :=
  onePair 1315 (pair_covered ret_all_complete scope ranks1315 linked (by decide +kernel) 1315 22 (by decide)
    rows1315 rows2186 actual1315 actual2186 refl1315 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1315))

private theorem pair1316 : RangePair 1316 1317 :=
  onePair 1316 (pair_covered ret_all_complete scope ranks1316 linked (by decide +kernel) 1316 22 (by decide)
    rows1316 rows2185 actual1316 actual2185 refl1316 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1316))

private theorem pair1317 : RangePair 1317 1318 :=
  onePair 1317 (pair_covered ret_all_complete scope ranks1317 linked (by decide +kernel) 1317 22 (by decide)
    rows1317 rows2184 actual1317 actual2184 refl1317 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1317))

private theorem pair1318 : RangePair 1318 1319 :=
  onePair 1318 (pair_covered ret_all_complete scope ranks1318 linked (by decide +kernel) 1318 22 (by decide)
    rows1318 rows2183 actual1318 actual2183 refl1318 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1318))

private theorem pair1319 : RangePair 1319 1320 :=
  onePair 1319 (pair_covered ret_all_complete scope ranks1319 linked (by decide +kernel) 1319 22 (by decide)
    rows1319 rows2182 actual1319 actual2182 refl1319 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1319))

private theorem pair1320 : RangePair 1320 1321 :=
  onePair 1320 (pair_covered ret_all_complete scope ranks1320 linked (by decide +kernel) 1320 22 (by decide)
    rows1320 rows2181 actual1320 actual2181 refl1320 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1320))

private theorem pair1321 : RangePair 1321 1322 :=
  onePair 1321 (pair_covered ret_all_complete scope ranks1321 linked (by decide +kernel) 1321 22 (by decide)
    rows1321 rows2180 actual1321 actual2180 refl1321 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1321))

private theorem pair1322 : RangePair 1322 1323 :=
  onePair 1322 (pair_covered ret_all_complete scope ranks1322 linked (by decide +kernel) 1322 22 (by decide)
    rows1322 rows2179 actual1322 actual2179 refl1322 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1322))

private theorem pair1323 : RangePair 1323 1324 :=
  onePair 1323 (pair_covered ret_all_complete scope ranks1323 linked (by decide +kernel) 1323 22 (by decide)
    rows1323 rows2178 actual1323 actual2178 refl1323 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1323))

private theorem pair1324 : RangePair 1324 1325 :=
  onePair 1324 (pair_covered ret_all_complete scope ranks1324 linked (by decide +kernel) 1324 22 (by decide)
    rows1324 rows2177 actual1324 actual2177 refl1324 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1324))

private theorem pair1325 : RangePair 1325 1326 :=
  onePair 1325 (pair_covered ret_all_complete scope ranks1325 linked (by decide +kernel) 1325 22 (by decide)
    rows1325 rows2176 actual1325 actual2176 refl1325 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1325))

private theorem pair1326 : RangePair 1326 1327 :=
  onePair 1326 (pair_covered ret_all_complete scope ranks1326 linked (by decide +kernel) 1326 22 (by decide)
    rows1326 rows2175 actual1326 actual2175 refl1326 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1326))

private theorem pair1327 : RangePair 1327 1328 :=
  onePair 1327 (pair_covered ret_all_complete scope ranks1327 linked (by decide +kernel) 1327 22 (by decide)
    rows1327 rows2174 actual1327 actual2174 refl1327 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1327))

private theorem pair1328 : RangePair 1328 1329 :=
  onePair 1328 (pair_covered ret_all_complete scope ranks1328 linked (by decide +kernel) 1328 22 (by decide)
    rows1328 rows2173 actual1328 actual2173 refl1328 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1328))

private theorem pair1329 : RangePair 1329 1330 :=
  onePair 1329 (pair_covered ret_all_complete scope ranks1329 linked (by decide +kernel) 1329 22 (by decide)
    rows1329 rows2172 actual1329 actual2172 refl1329 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1329))

private theorem pair1330 : RangePair 1330 1331 :=
  onePair 1330 (pair_covered ret_all_complete scope ranks1330 linked (by decide +kernel) 1330 22 (by decide)
    rows1330 rows2171 actual1330 actual2171 refl1330 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1330))

private theorem pair1331 : RangePair 1331 1332 :=
  onePair 1331 (pair_covered ret_all_complete scope ranks1331 linked (by decide +kernel) 1331 22 (by decide)
    rows1331 rows2170 actual1331 actual2170 refl1331 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1331))

private theorem pair1332 : RangePair 1332 1333 :=
  onePair 1332 (pair_covered ret_all_complete scope ranks1332 linked (by decide +kernel) 1332 22 (by decide)
    rows1332 rows2169 actual1332 actual2169 refl1332 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1332))

theorem complete : RangePair 1312 1333 := 
  (joinPair (joinPair (joinPair (joinPair pair1312 pair1313) (joinPair pair1314 (joinPair pair1315 pair1316))) (joinPair (joinPair pair1317 pair1318) (joinPair pair1319 (joinPair pair1320 pair1321)))) (joinPair (joinPair (joinPair pair1322 pair1323) (joinPair pair1324 (joinPair pair1325 pair1326))) (joinPair (joinPair pair1327 (joinPair pair1328 pair1329)) (joinPair pair1330 (joinPair pair1331 pair1332)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1312_1333
