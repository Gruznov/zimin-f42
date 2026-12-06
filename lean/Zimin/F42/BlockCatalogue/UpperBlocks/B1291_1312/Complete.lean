import Zimin.F42.BlockCatalogue.UpperBlocks.B1291_1312.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1291_1312
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk21248 {r : LabelGraph.Row} (h : r ∈ r021248) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk21376 {r : LabelGraph.Row} (h : r ∈ r021376) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk21504 {r : LabelGraph.Row} (h : r ∈ r021504) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk34176 {r : LabelGraph.Row} (h : r ∈ r034176) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34304 {r : LabelGraph.Row} (h : r ∈ r034304) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34432 {r : LabelGraph.Row} (h : r ∈ r034432) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1291 : rows1291 = (r021248.drop 47).take 15 := by decide +kernel
theorem actual1291 (r : LabelGraph.Row) (hr : r ∈ rows1291) : r ∈ blockRows := by
  rw [src1291] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src1292 : rows1292 = (r021248.drop 62).take 15 := by decide +kernel
theorem actual1292 (r : LabelGraph.Row) (hr : r ∈ rows1292) : r ∈ blockRows := by
  rw [src1292] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src1293 : rows1293 = (r021248.drop 77).take 17 := by decide +kernel
theorem actual1293 (r : LabelGraph.Row) (hr : r ∈ rows1293) : r ∈ blockRows := by
  rw [src1293] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src1294 : rows1294 = (r021248.drop 94).take 15 := by decide +kernel
theorem actual1294 (r : LabelGraph.Row) (hr : r ∈ rows1294) : r ∈ blockRows := by
  rw [src1294] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src1295 : rows1295 = (r021248.drop 109).take 15 := by decide +kernel
theorem actual1295 (r : LabelGraph.Row) (hr : r ∈ rows1295) : r ∈ blockRows := by
  rw [src1295] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src1296 : rows1296 = (r021248.drop 124).take 4 ++ (r021376.drop 0).take 11 := by decide +kernel
theorem actual1296 (r : LabelGraph.Row) (hr : r ∈ rows1296) : r ∈ blockRows := by
  rw [src1296] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk21248 (mem_slice rfl h)) (fun h => chunk21376 (mem_slice rfl h))

private theorem src1297 : rows1297 = (r021376.drop 11).take 15 := by decide +kernel
theorem actual1297 (r : LabelGraph.Row) (hr : r ∈ rows1297) : r ∈ blockRows := by
  rw [src1297] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1298 : rows1298 = (r021376.drop 26).take 7 := by decide +kernel
theorem actual1298 (r : LabelGraph.Row) (hr : r ∈ rows1298) : r ∈ blockRows := by
  rw [src1298] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1299 : rows1299 = (r021376.drop 33).take 15 := by decide +kernel
theorem actual1299 (r : LabelGraph.Row) (hr : r ∈ rows1299) : r ∈ blockRows := by
  rw [src1299] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1300 : rows1300 = (r021376.drop 48).take 11 := by decide +kernel
theorem actual1300 (r : LabelGraph.Row) (hr : r ∈ rows1300) : r ∈ blockRows := by
  rw [src1300] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1301 : rows1301 = (r021376.drop 59).take 12 := by decide +kernel
theorem actual1301 (r : LabelGraph.Row) (hr : r ∈ rows1301) : r ∈ blockRows := by
  rw [src1301] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1302 : rows1302 = (r021376.drop 71).take 18 := by decide +kernel
theorem actual1302 (r : LabelGraph.Row) (hr : r ∈ rows1302) : r ∈ blockRows := by
  rw [src1302] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1303 : rows1303 = (r021376.drop 89).take 15 := by decide +kernel
theorem actual1303 (r : LabelGraph.Row) (hr : r ∈ rows1303) : r ∈ blockRows := by
  rw [src1303] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1304 : rows1304 = (r021376.drop 104).take 12 := by decide +kernel
theorem actual1304 (r : LabelGraph.Row) (hr : r ∈ rows1304) : r ∈ blockRows := by
  rw [src1304] at hr
  exact chunk21376 (mem_slice rfl hr)

private theorem src1305 : rows1305 = (r021376.drop 116).take 12 ++ (r021504.drop 0).take 6 := by decide +kernel
theorem actual1305 (r : LabelGraph.Row) (hr : r ∈ rows1305) : r ∈ blockRows := by
  rw [src1305] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk21376 (mem_slice rfl h)) (fun h => chunk21504 (mem_slice rfl h))

private theorem src1306 : rows1306 = (r021504.drop 6).take 15 := by decide +kernel
theorem actual1306 (r : LabelGraph.Row) (hr : r ∈ rows1306) : r ∈ blockRows := by
  rw [src1306] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src1307 : rows1307 = (r021504.drop 21).take 11 := by decide +kernel
theorem actual1307 (r : LabelGraph.Row) (hr : r ∈ rows1307) : r ∈ blockRows := by
  rw [src1307] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src1308 : rows1308 = (r021504.drop 32).take 15 := by decide +kernel
theorem actual1308 (r : LabelGraph.Row) (hr : r ∈ rows1308) : r ∈ blockRows := by
  rw [src1308] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src1309 : rows1309 = (r021504.drop 47).take 15 := by decide +kernel
theorem actual1309 (r : LabelGraph.Row) (hr : r ∈ rows1309) : r ∈ blockRows := by
  rw [src1309] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src1310 : rows1310 = (r021504.drop 62).take 11 := by decide +kernel
theorem actual1310 (r : LabelGraph.Row) (hr : r ∈ rows1310) : r ∈ blockRows := by
  rw [src1310] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src1311 : rows1311 = (r021504.drop 73).take 12 := by decide +kernel
theorem actual1311 (r : LabelGraph.Row) (hr : r ∈ rows1311) : r ∈ blockRows := by
  rw [src1311] at hr
  exact chunk21504 (mem_slice rfl hr)

private theorem src2190 : rows2190 = (r034176.drop 49).take 12 := by decide +kernel
theorem actual2190 (r : LabelGraph.Row) (hr : r ∈ rows2190) : r ∈ blockRows := by
  rw [src2190] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2191 : rows2191 = (r034176.drop 61).take 11 := by decide +kernel
theorem actual2191 (r : LabelGraph.Row) (hr : r ∈ rows2191) : r ∈ blockRows := by
  rw [src2191] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2192 : rows2192 = (r034176.drop 72).take 15 := by decide +kernel
theorem actual2192 (r : LabelGraph.Row) (hr : r ∈ rows2192) : r ∈ blockRows := by
  rw [src2192] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2193 : rows2193 = (r034176.drop 87).take 15 := by decide +kernel
theorem actual2193 (r : LabelGraph.Row) (hr : r ∈ rows2193) : r ∈ blockRows := by
  rw [src2193] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2194 : rows2194 = (r034176.drop 102).take 11 := by decide +kernel
theorem actual2194 (r : LabelGraph.Row) (hr : r ∈ rows2194) : r ∈ blockRows := by
  rw [src2194] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2195 : rows2195 = (r034176.drop 113).take 15 := by decide +kernel
theorem actual2195 (r : LabelGraph.Row) (hr : r ∈ rows2195) : r ∈ blockRows := by
  rw [src2195] at hr
  exact chunk34176 (mem_slice rfl hr)

private theorem src2196 : rows2196 = (r034304.drop 0).take 18 := by decide +kernel
theorem actual2196 (r : LabelGraph.Row) (hr : r ∈ rows2196) : r ∈ blockRows := by
  rw [src2196] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2197 : rows2197 = (r034304.drop 18).take 12 := by decide +kernel
theorem actual2197 (r : LabelGraph.Row) (hr : r ∈ rows2197) : r ∈ blockRows := by
  rw [src2197] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2198 : rows2198 = (r034304.drop 30).take 15 := by decide +kernel
theorem actual2198 (r : LabelGraph.Row) (hr : r ∈ rows2198) : r ∈ blockRows := by
  rw [src2198] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2199 : rows2199 = (r034304.drop 45).take 18 := by decide +kernel
theorem actual2199 (r : LabelGraph.Row) (hr : r ∈ rows2199) : r ∈ blockRows := by
  rw [src2199] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2200 : rows2200 = (r034304.drop 63).take 12 := by decide +kernel
theorem actual2200 (r : LabelGraph.Row) (hr : r ∈ rows2200) : r ∈ blockRows := by
  rw [src2200] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2201 : rows2201 = (r034304.drop 75).take 11 := by decide +kernel
theorem actual2201 (r : LabelGraph.Row) (hr : r ∈ rows2201) : r ∈ blockRows := by
  rw [src2201] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2202 : rows2202 = (r034304.drop 86).take 15 := by decide +kernel
theorem actual2202 (r : LabelGraph.Row) (hr : r ∈ rows2202) : r ∈ blockRows := by
  rw [src2202] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2203 : rows2203 = (r034304.drop 101).take 7 := by decide +kernel
theorem actual2203 (r : LabelGraph.Row) (hr : r ∈ rows2203) : r ∈ blockRows := by
  rw [src2203] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2204 : rows2204 = (r034304.drop 108).take 15 := by decide +kernel
theorem actual2204 (r : LabelGraph.Row) (hr : r ∈ rows2204) : r ∈ blockRows := by
  rw [src2204] at hr
  exact chunk34304 (mem_slice rfl hr)

private theorem src2205 : rows2205 = (r034304.drop 123).take 5 ++ (r034432.drop 0).take 10 := by decide +kernel
theorem actual2205 (r : LabelGraph.Row) (hr : r ∈ rows2205) : r ∈ blockRows := by
  rw [src2205] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk34304 (mem_slice rfl h)) (fun h => chunk34432 (mem_slice rfl h))

private theorem src2206 : rows2206 = (r034432.drop 10).take 15 := by decide +kernel
theorem actual2206 (r : LabelGraph.Row) (hr : r ∈ rows2206) : r ∈ blockRows := by
  rw [src2206] at hr
  exact chunk34432 (mem_slice rfl hr)

private theorem src2207 : rows2207 = (r034432.drop 25).take 15 := by decide +kernel
theorem actual2207 (r : LabelGraph.Row) (hr : r ∈ rows2207) : r ∈ blockRows := by
  rw [src2207] at hr
  exact chunk34432 (mem_slice rfl hr)

private theorem src2208 : rows2208 = (r034432.drop 40).take 17 := by decide +kernel
theorem actual2208 (r : LabelGraph.Row) (hr : r ∈ rows2208) : r ∈ blockRows := by
  rw [src2208] at hr
  exact chunk34432 (mem_slice rfl hr)

private theorem src2209 : rows2209 = (r034432.drop 57).take 15 := by decide +kernel
theorem actual2209 (r : LabelGraph.Row) (hr : r ∈ rows2209) : r ∈ blockRows := by
  rw [src2209] at hr
  exact chunk34432 (mem_slice rfl hr)

private theorem src2210 : rows2210 = (r034432.drop 72).take 15 := by decide +kernel
theorem actual2210 (r : LabelGraph.Row) (hr : r ∈ rows2210) : r ∈ blockRows := by
  rw [src2210] at hr
  exact chunk34432 (mem_slice rfl hr)

theorem refl1291 : ∀ r ∈ rows1291, ∃ q ∈ rows2210, MirrorRow r q :=
  reflectRow_reached rows1291 rows2210 (by decide +kernel)

theorem refl1292 : ∀ r ∈ rows1292, ∃ q ∈ rows2209, MirrorRow r q :=
  reflectRow_reached rows1292 rows2209 (by decide +kernel)

theorem refl1293 : ∀ r ∈ rows1293, ∃ q ∈ rows2208, MirrorRow r q :=
  reflectRow_reached rows1293 rows2208 (by decide +kernel)

theorem refl1294 : ∀ r ∈ rows1294, ∃ q ∈ rows2207, MirrorRow r q :=
  reflectRow_reached rows1294 rows2207 (by decide +kernel)

theorem refl1295 : ∀ r ∈ rows1295, ∃ q ∈ rows2206, MirrorRow r q :=
  reflectRow_reached rows1295 rows2206 (by decide +kernel)

theorem refl1296 : ∀ r ∈ rows1296, ∃ q ∈ rows2205, MirrorRow r q :=
  reflectRow_reached rows1296 rows2205 (by decide +kernel)

theorem refl1297 : ∀ r ∈ rows1297, ∃ q ∈ rows2204, MirrorRow r q :=
  reflectRow_reached rows1297 rows2204 (by decide +kernel)

theorem refl1298 : ∀ r ∈ rows1298, ∃ q ∈ rows2203, MirrorRow r q :=
  reflectRow_reached rows1298 rows2203 (by decide +kernel)

theorem refl1299 : ∀ r ∈ rows1299, ∃ q ∈ rows2202, MirrorRow r q :=
  reflectRow_reached rows1299 rows2202 (by decide +kernel)

theorem refl1300 : ∀ r ∈ rows1300, ∃ q ∈ rows2201, MirrorRow r q :=
  reflectRow_reached rows1300 rows2201 (by decide +kernel)

theorem refl1301 : ∀ r ∈ rows1301, ∃ q ∈ rows2200, MirrorRow r q :=
  reflectRow_reached rows1301 rows2200 (by decide +kernel)

theorem refl1302 : ∀ r ∈ rows1302, ∃ q ∈ rows2199, MirrorRow r q :=
  reflectRow_reached rows1302 rows2199 (by decide +kernel)

theorem refl1303 : ∀ r ∈ rows1303, ∃ q ∈ rows2198, MirrorRow r q :=
  reflectRow_reached rows1303 rows2198 (by decide +kernel)

theorem refl1304 : ∀ r ∈ rows1304, ∃ q ∈ rows2197, MirrorRow r q :=
  reflectRow_reached rows1304 rows2197 (by decide +kernel)

theorem refl1305 : ∀ r ∈ rows1305, ∃ q ∈ rows2196, MirrorRow r q :=
  reflectRow_reached rows1305 rows2196 (by decide +kernel)

theorem refl1306 : ∀ r ∈ rows1306, ∃ q ∈ rows2195, MirrorRow r q :=
  reflectRow_reached rows1306 rows2195 (by decide +kernel)

theorem refl1307 : ∀ r ∈ rows1307, ∃ q ∈ rows2194, MirrorRow r q :=
  reflectRow_reached rows1307 rows2194 (by decide +kernel)

theorem refl1308 : ∀ r ∈ rows1308, ∃ q ∈ rows2193, MirrorRow r q :=
  reflectRow_reached rows1308 rows2193 (by decide +kernel)

theorem refl1309 : ∀ r ∈ rows1309, ∃ q ∈ rows2192, MirrorRow r q :=
  reflectRow_reached rows1309 rows2192 (by decide +kernel)

theorem refl1310 : ∀ r ∈ rows1310, ∃ q ∈ rows2191, MirrorRow r q :=
  reflectRow_reached rows1310 rows2191 (by decide +kernel)

theorem refl1311 : ∀ r ∈ rows1311, ∃ q ∈ rows2190, MirrorRow r q :=
  reflectRow_reached rows1311 rows2190 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1291 : RangePair 1291 1292 :=
  onePair 1291 (pair_covered ret_all_complete scope ranks1291 linked (by decide +kernel) 1291 22 (by decide)
    rows1291 rows2210 actual1291 actual2210 refl1291 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1291))

private theorem pair1292 : RangePair 1292 1293 :=
  onePair 1292 (pair_covered ret_all_complete scope ranks1292 linked (by decide +kernel) 1292 22 (by decide)
    rows1292 rows2209 actual1292 actual2209 refl1292 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1292))

private theorem pair1293 : RangePair 1293 1294 :=
  onePair 1293 (pair_covered ret_all_complete scope ranks1293 linked (by decide +kernel) 1293 22 (by decide)
    rows1293 rows2208 actual1293 actual2208 refl1293 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1293))

private theorem pair1294 : RangePair 1294 1295 :=
  onePair 1294 (pair_covered ret_all_complete scope ranks1294 linked (by decide +kernel) 1294 22 (by decide)
    rows1294 rows2207 actual1294 actual2207 refl1294 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1294))

private theorem pair1295 : RangePair 1295 1296 :=
  onePair 1295 (pair_covered ret_all_complete scope ranks1295 linked (by decide +kernel) 1295 22 (by decide)
    rows1295 rows2206 actual1295 actual2206 refl1295 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1295))

private theorem pair1296 : RangePair 1296 1297 :=
  onePair 1296 (pair_covered ret_all_complete scope ranks1296 linked (by decide +kernel) 1296 22 (by decide)
    rows1296 rows2205 actual1296 actual2205 refl1296 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1296))

private theorem pair1297 : RangePair 1297 1298 :=
  onePair 1297 (pair_covered ret_all_complete scope ranks1297 linked (by decide +kernel) 1297 22 (by decide)
    rows1297 rows2204 actual1297 actual2204 refl1297 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1297))

private theorem pair1298 : RangePair 1298 1299 :=
  onePair 1298 (pair_covered ret_all_complete scope ranks1298 linked (by decide +kernel) 1298 22 (by decide)
    rows1298 rows2203 actual1298 actual2203 refl1298 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1298))

private theorem pair1299 : RangePair 1299 1300 :=
  onePair 1299 (pair_covered ret_all_complete scope ranks1299 linked (by decide +kernel) 1299 22 (by decide)
    rows1299 rows2202 actual1299 actual2202 refl1299 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1299))

private theorem pair1300 : RangePair 1300 1301 :=
  onePair 1300 (pair_covered ret_all_complete scope ranks1300 linked (by decide +kernel) 1300 22 (by decide)
    rows1300 rows2201 actual1300 actual2201 refl1300 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1300))

private theorem pair1301 : RangePair 1301 1302 :=
  onePair 1301 (pair_covered ret_all_complete scope ranks1301 linked (by decide +kernel) 1301 22 (by decide)
    rows1301 rows2200 actual1301 actual2200 refl1301 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1301))

private theorem pair1302 : RangePair 1302 1303 :=
  onePair 1302 (pair_covered ret_all_complete scope ranks1302 linked (by decide +kernel) 1302 22 (by decide)
    rows1302 rows2199 actual1302 actual2199 refl1302 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1302))

private theorem pair1303 : RangePair 1303 1304 :=
  onePair 1303 (pair_covered ret_all_complete scope ranks1303 linked (by decide +kernel) 1303 22 (by decide)
    rows1303 rows2198 actual1303 actual2198 refl1303 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1303))

private theorem pair1304 : RangePair 1304 1305 :=
  onePair 1304 (pair_covered ret_all_complete scope ranks1304 linked (by decide +kernel) 1304 22 (by decide)
    rows1304 rows2197 actual1304 actual2197 refl1304 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1304))

private theorem pair1305 : RangePair 1305 1306 :=
  onePair 1305 (pair_covered ret_all_complete scope ranks1305 linked (by decide +kernel) 1305 22 (by decide)
    rows1305 rows2196 actual1305 actual2196 refl1305 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1305))

private theorem pair1306 : RangePair 1306 1307 :=
  onePair 1306 (pair_covered ret_all_complete scope ranks1306 linked (by decide +kernel) 1306 22 (by decide)
    rows1306 rows2195 actual1306 actual2195 refl1306 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1306))

private theorem pair1307 : RangePair 1307 1308 :=
  onePair 1307 (pair_covered ret_all_complete scope ranks1307 linked (by decide +kernel) 1307 22 (by decide)
    rows1307 rows2194 actual1307 actual2194 refl1307 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1307))

private theorem pair1308 : RangePair 1308 1309 :=
  onePair 1308 (pair_covered ret_all_complete scope ranks1308 linked (by decide +kernel) 1308 22 (by decide)
    rows1308 rows2193 actual1308 actual2193 refl1308 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1308))

private theorem pair1309 : RangePair 1309 1310 :=
  onePair 1309 (pair_covered ret_all_complete scope ranks1309 linked (by decide +kernel) 1309 22 (by decide)
    rows1309 rows2192 actual1309 actual2192 refl1309 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1309))

private theorem pair1310 : RangePair 1310 1311 :=
  onePair 1310 (pair_covered ret_all_complete scope ranks1310 linked (by decide +kernel) 1310 22 (by decide)
    rows1310 rows2191 actual1310 actual2191 refl1310 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1310))

private theorem pair1311 : RangePair 1311 1312 :=
  onePair 1311 (pair_covered ret_all_complete scope ranks1311 linked (by decide +kernel) 1311 22 (by decide)
    rows1311 rows2190 actual1311 actual2190 refl1311 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1311))

theorem complete : RangePair 1291 1312 := 
  (joinPair (joinPair (joinPair (joinPair pair1291 pair1292) (joinPair pair1293 (joinPair pair1294 pair1295))) (joinPair (joinPair pair1296 pair1297) (joinPair pair1298 (joinPair pair1299 pair1300)))) (joinPair (joinPair (joinPair pair1301 pair1302) (joinPair pair1303 (joinPair pair1304 pair1305))) (joinPair (joinPair pair1306 (joinPair pair1307 pair1308)) (joinPair pair1309 (joinPair pair1310 pair1311)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1291_1312
