import Zimin.F42.BlockCatalogue.UpperBlocks.B1228_1249.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1228_1249
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk20352 {r : LabelGraph.Row} (h : r ∈ r020352) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk20480 {r : LabelGraph.Row} (h : r ∈ r020480) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk20608 {r : LabelGraph.Row} (h : r ∈ r020608) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk35072 {r : LabelGraph.Row} (h : r ∈ r035072) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35200 {r : LabelGraph.Row} (h : r ∈ r035200) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35328 {r : LabelGraph.Row} (h : r ∈ r035328) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1228 : rows1228 = (r020352.drop 48).take 15 := by decide +kernel
theorem actual1228 (r : LabelGraph.Row) (hr : r ∈ rows1228) : r ∈ blockRows := by
  rw [src1228] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src1229 : rows1229 = (r020352.drop 63).take 15 := by decide +kernel
theorem actual1229 (r : LabelGraph.Row) (hr : r ∈ rows1229) : r ∈ blockRows := by
  rw [src1229] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src1230 : rows1230 = (r020352.drop 78).take 17 := by decide +kernel
theorem actual1230 (r : LabelGraph.Row) (hr : r ∈ rows1230) : r ∈ blockRows := by
  rw [src1230] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src1231 : rows1231 = (r020352.drop 95).take 15 := by decide +kernel
theorem actual1231 (r : LabelGraph.Row) (hr : r ∈ rows1231) : r ∈ blockRows := by
  rw [src1231] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src1232 : rows1232 = (r020352.drop 110).take 15 := by decide +kernel
theorem actual1232 (r : LabelGraph.Row) (hr : r ∈ rows1232) : r ∈ blockRows := by
  rw [src1232] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src1233 : rows1233 = (r020352.drop 125).take 3 ++ (r020480.drop 0).take 12 := by decide +kernel
theorem actual1233 (r : LabelGraph.Row) (hr : r ∈ rows1233) : r ∈ blockRows := by
  rw [src1233] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20352 (mem_slice rfl h)) (fun h => chunk20480 (mem_slice rfl h))

private theorem src1234 : rows1234 = (r020480.drop 12).take 15 := by decide +kernel
theorem actual1234 (r : LabelGraph.Row) (hr : r ∈ rows1234) : r ∈ blockRows := by
  rw [src1234] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1235 : rows1235 = (r020480.drop 27).take 7 := by decide +kernel
theorem actual1235 (r : LabelGraph.Row) (hr : r ∈ rows1235) : r ∈ blockRows := by
  rw [src1235] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1236 : rows1236 = (r020480.drop 34).take 15 := by decide +kernel
theorem actual1236 (r : LabelGraph.Row) (hr : r ∈ rows1236) : r ∈ blockRows := by
  rw [src1236] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1237 : rows1237 = (r020480.drop 49).take 11 := by decide +kernel
theorem actual1237 (r : LabelGraph.Row) (hr : r ∈ rows1237) : r ∈ blockRows := by
  rw [src1237] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1238 : rows1238 = (r020480.drop 60).take 12 := by decide +kernel
theorem actual1238 (r : LabelGraph.Row) (hr : r ∈ rows1238) : r ∈ blockRows := by
  rw [src1238] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1239 : rows1239 = (r020480.drop 72).take 18 := by decide +kernel
theorem actual1239 (r : LabelGraph.Row) (hr : r ∈ rows1239) : r ∈ blockRows := by
  rw [src1239] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1240 : rows1240 = (r020480.drop 90).take 15 := by decide +kernel
theorem actual1240 (r : LabelGraph.Row) (hr : r ∈ rows1240) : r ∈ blockRows := by
  rw [src1240] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1241 : rows1241 = (r020480.drop 105).take 12 := by decide +kernel
theorem actual1241 (r : LabelGraph.Row) (hr : r ∈ rows1241) : r ∈ blockRows := by
  rw [src1241] at hr
  exact chunk20480 (mem_slice rfl hr)

private theorem src1242 : rows1242 = (r020480.drop 117).take 11 ++ (r020608.drop 0).take 7 := by decide +kernel
theorem actual1242 (r : LabelGraph.Row) (hr : r ∈ rows1242) : r ∈ blockRows := by
  rw [src1242] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20480 (mem_slice rfl h)) (fun h => chunk20608 (mem_slice rfl h))

private theorem src1243 : rows1243 = (r020608.drop 7).take 15 := by decide +kernel
theorem actual1243 (r : LabelGraph.Row) (hr : r ∈ rows1243) : r ∈ blockRows := by
  rw [src1243] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src1244 : rows1244 = (r020608.drop 22).take 11 := by decide +kernel
theorem actual1244 (r : LabelGraph.Row) (hr : r ∈ rows1244) : r ∈ blockRows := by
  rw [src1244] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src1245 : rows1245 = (r020608.drop 33).take 15 := by decide +kernel
theorem actual1245 (r : LabelGraph.Row) (hr : r ∈ rows1245) : r ∈ blockRows := by
  rw [src1245] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src1246 : rows1246 = (r020608.drop 48).take 15 := by decide +kernel
theorem actual1246 (r : LabelGraph.Row) (hr : r ∈ rows1246) : r ∈ blockRows := by
  rw [src1246] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src1247 : rows1247 = (r020608.drop 63).take 11 := by decide +kernel
theorem actual1247 (r : LabelGraph.Row) (hr : r ∈ rows1247) : r ∈ blockRows := by
  rw [src1247] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src1248 : rows1248 = (r020608.drop 74).take 12 := by decide +kernel
theorem actual1248 (r : LabelGraph.Row) (hr : r ∈ rows1248) : r ∈ blockRows := by
  rw [src1248] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src2253 : rows2253 = (r035072.drop 48).take 12 := by decide +kernel
theorem actual2253 (r : LabelGraph.Row) (hr : r ∈ rows2253) : r ∈ blockRows := by
  rw [src2253] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2254 : rows2254 = (r035072.drop 60).take 11 := by decide +kernel
theorem actual2254 (r : LabelGraph.Row) (hr : r ∈ rows2254) : r ∈ blockRows := by
  rw [src2254] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2255 : rows2255 = (r035072.drop 71).take 15 := by decide +kernel
theorem actual2255 (r : LabelGraph.Row) (hr : r ∈ rows2255) : r ∈ blockRows := by
  rw [src2255] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2256 : rows2256 = (r035072.drop 86).take 15 := by decide +kernel
theorem actual2256 (r : LabelGraph.Row) (hr : r ∈ rows2256) : r ∈ blockRows := by
  rw [src2256] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2257 : rows2257 = (r035072.drop 101).take 11 := by decide +kernel
theorem actual2257 (r : LabelGraph.Row) (hr : r ∈ rows2257) : r ∈ blockRows := by
  rw [src2257] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2258 : rows2258 = (r035072.drop 112).take 15 := by decide +kernel
theorem actual2258 (r : LabelGraph.Row) (hr : r ∈ rows2258) : r ∈ blockRows := by
  rw [src2258] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2259 : rows2259 = (r035072.drop 127).take 1 ++ (r035200.drop 0).take 17 := by decide +kernel
theorem actual2259 (r : LabelGraph.Row) (hr : r ∈ rows2259) : r ∈ blockRows := by
  rw [src2259] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk35072 (mem_slice rfl h)) (fun h => chunk35200 (mem_slice rfl h))

private theorem src2260 : rows2260 = (r035200.drop 17).take 12 := by decide +kernel
theorem actual2260 (r : LabelGraph.Row) (hr : r ∈ rows2260) : r ∈ blockRows := by
  rw [src2260] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2261 : rows2261 = (r035200.drop 29).take 15 := by decide +kernel
theorem actual2261 (r : LabelGraph.Row) (hr : r ∈ rows2261) : r ∈ blockRows := by
  rw [src2261] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2262 : rows2262 = (r035200.drop 44).take 18 := by decide +kernel
theorem actual2262 (r : LabelGraph.Row) (hr : r ∈ rows2262) : r ∈ blockRows := by
  rw [src2262] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2263 : rows2263 = (r035200.drop 62).take 12 := by decide +kernel
theorem actual2263 (r : LabelGraph.Row) (hr : r ∈ rows2263) : r ∈ blockRows := by
  rw [src2263] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2264 : rows2264 = (r035200.drop 74).take 11 := by decide +kernel
theorem actual2264 (r : LabelGraph.Row) (hr : r ∈ rows2264) : r ∈ blockRows := by
  rw [src2264] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2265 : rows2265 = (r035200.drop 85).take 15 := by decide +kernel
theorem actual2265 (r : LabelGraph.Row) (hr : r ∈ rows2265) : r ∈ blockRows := by
  rw [src2265] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2266 : rows2266 = (r035200.drop 100).take 7 := by decide +kernel
theorem actual2266 (r : LabelGraph.Row) (hr : r ∈ rows2266) : r ∈ blockRows := by
  rw [src2266] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2267 : rows2267 = (r035200.drop 107).take 15 := by decide +kernel
theorem actual2267 (r : LabelGraph.Row) (hr : r ∈ rows2267) : r ∈ blockRows := by
  rw [src2267] at hr
  exact chunk35200 (mem_slice rfl hr)

private theorem src2268 : rows2268 = (r035200.drop 122).take 6 ++ (r035328.drop 0).take 9 := by decide +kernel
theorem actual2268 (r : LabelGraph.Row) (hr : r ∈ rows2268) : r ∈ blockRows := by
  rw [src2268] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk35200 (mem_slice rfl h)) (fun h => chunk35328 (mem_slice rfl h))

private theorem src2269 : rows2269 = (r035328.drop 9).take 15 := by decide +kernel
theorem actual2269 (r : LabelGraph.Row) (hr : r ∈ rows2269) : r ∈ blockRows := by
  rw [src2269] at hr
  exact chunk35328 (mem_slice rfl hr)

private theorem src2270 : rows2270 = (r035328.drop 24).take 15 := by decide +kernel
theorem actual2270 (r : LabelGraph.Row) (hr : r ∈ rows2270) : r ∈ blockRows := by
  rw [src2270] at hr
  exact chunk35328 (mem_slice rfl hr)

private theorem src2271 : rows2271 = (r035328.drop 39).take 17 := by decide +kernel
theorem actual2271 (r : LabelGraph.Row) (hr : r ∈ rows2271) : r ∈ blockRows := by
  rw [src2271] at hr
  exact chunk35328 (mem_slice rfl hr)

private theorem src2272 : rows2272 = (r035328.drop 56).take 15 := by decide +kernel
theorem actual2272 (r : LabelGraph.Row) (hr : r ∈ rows2272) : r ∈ blockRows := by
  rw [src2272] at hr
  exact chunk35328 (mem_slice rfl hr)

private theorem src2273 : rows2273 = (r035328.drop 71).take 15 := by decide +kernel
theorem actual2273 (r : LabelGraph.Row) (hr : r ∈ rows2273) : r ∈ blockRows := by
  rw [src2273] at hr
  exact chunk35328 (mem_slice rfl hr)

theorem refl1228 : ∀ r ∈ rows1228, ∃ q ∈ rows2273, MirrorRow r q :=
  reflectRow_reached rows1228 rows2273 (by decide +kernel)

theorem refl1229 : ∀ r ∈ rows1229, ∃ q ∈ rows2272, MirrorRow r q :=
  reflectRow_reached rows1229 rows2272 (by decide +kernel)

theorem refl1230 : ∀ r ∈ rows1230, ∃ q ∈ rows2271, MirrorRow r q :=
  reflectRow_reached rows1230 rows2271 (by decide +kernel)

theorem refl1231 : ∀ r ∈ rows1231, ∃ q ∈ rows2270, MirrorRow r q :=
  reflectRow_reached rows1231 rows2270 (by decide +kernel)

theorem refl1232 : ∀ r ∈ rows1232, ∃ q ∈ rows2269, MirrorRow r q :=
  reflectRow_reached rows1232 rows2269 (by decide +kernel)

theorem refl1233 : ∀ r ∈ rows1233, ∃ q ∈ rows2268, MirrorRow r q :=
  reflectRow_reached rows1233 rows2268 (by decide +kernel)

theorem refl1234 : ∀ r ∈ rows1234, ∃ q ∈ rows2267, MirrorRow r q :=
  reflectRow_reached rows1234 rows2267 (by decide +kernel)

theorem refl1235 : ∀ r ∈ rows1235, ∃ q ∈ rows2266, MirrorRow r q :=
  reflectRow_reached rows1235 rows2266 (by decide +kernel)

theorem refl1236 : ∀ r ∈ rows1236, ∃ q ∈ rows2265, MirrorRow r q :=
  reflectRow_reached rows1236 rows2265 (by decide +kernel)

theorem refl1237 : ∀ r ∈ rows1237, ∃ q ∈ rows2264, MirrorRow r q :=
  reflectRow_reached rows1237 rows2264 (by decide +kernel)

theorem refl1238 : ∀ r ∈ rows1238, ∃ q ∈ rows2263, MirrorRow r q :=
  reflectRow_reached rows1238 rows2263 (by decide +kernel)

theorem refl1239 : ∀ r ∈ rows1239, ∃ q ∈ rows2262, MirrorRow r q :=
  reflectRow_reached rows1239 rows2262 (by decide +kernel)

theorem refl1240 : ∀ r ∈ rows1240, ∃ q ∈ rows2261, MirrorRow r q :=
  reflectRow_reached rows1240 rows2261 (by decide +kernel)

theorem refl1241 : ∀ r ∈ rows1241, ∃ q ∈ rows2260, MirrorRow r q :=
  reflectRow_reached rows1241 rows2260 (by decide +kernel)

theorem refl1242 : ∀ r ∈ rows1242, ∃ q ∈ rows2259, MirrorRow r q :=
  reflectRow_reached rows1242 rows2259 (by decide +kernel)

theorem refl1243 : ∀ r ∈ rows1243, ∃ q ∈ rows2258, MirrorRow r q :=
  reflectRow_reached rows1243 rows2258 (by decide +kernel)

theorem refl1244 : ∀ r ∈ rows1244, ∃ q ∈ rows2257, MirrorRow r q :=
  reflectRow_reached rows1244 rows2257 (by decide +kernel)

theorem refl1245 : ∀ r ∈ rows1245, ∃ q ∈ rows2256, MirrorRow r q :=
  reflectRow_reached rows1245 rows2256 (by decide +kernel)

theorem refl1246 : ∀ r ∈ rows1246, ∃ q ∈ rows2255, MirrorRow r q :=
  reflectRow_reached rows1246 rows2255 (by decide +kernel)

theorem refl1247 : ∀ r ∈ rows1247, ∃ q ∈ rows2254, MirrorRow r q :=
  reflectRow_reached rows1247 rows2254 (by decide +kernel)

theorem refl1248 : ∀ r ∈ rows1248, ∃ q ∈ rows2253, MirrorRow r q :=
  reflectRow_reached rows1248 rows2253 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1228 : RangePair 1228 1229 :=
  onePair 1228 (pair_covered ret_all_complete scope ranks1228 linked (by decide +kernel) 1228 22 (by decide)
    rows1228 rows2273 actual1228 actual2273 refl1228 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1228))

private theorem pair1229 : RangePair 1229 1230 :=
  onePair 1229 (pair_covered ret_all_complete scope ranks1229 linked (by decide +kernel) 1229 22 (by decide)
    rows1229 rows2272 actual1229 actual2272 refl1229 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1229))

private theorem pair1230 : RangePair 1230 1231 :=
  onePair 1230 (pair_covered ret_all_complete scope ranks1230 linked (by decide +kernel) 1230 22 (by decide)
    rows1230 rows2271 actual1230 actual2271 refl1230 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1230))

private theorem pair1231 : RangePair 1231 1232 :=
  onePair 1231 (pair_covered ret_all_complete scope ranks1231 linked (by decide +kernel) 1231 22 (by decide)
    rows1231 rows2270 actual1231 actual2270 refl1231 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1231))

private theorem pair1232 : RangePair 1232 1233 :=
  onePair 1232 (pair_covered ret_all_complete scope ranks1232 linked (by decide +kernel) 1232 22 (by decide)
    rows1232 rows2269 actual1232 actual2269 refl1232 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1232))

private theorem pair1233 : RangePair 1233 1234 :=
  onePair 1233 (pair_covered ret_all_complete scope ranks1233 linked (by decide +kernel) 1233 22 (by decide)
    rows1233 rows2268 actual1233 actual2268 refl1233 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1233))

private theorem pair1234 : RangePair 1234 1235 :=
  onePair 1234 (pair_covered ret_all_complete scope ranks1234 linked (by decide +kernel) 1234 22 (by decide)
    rows1234 rows2267 actual1234 actual2267 refl1234 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1234))

private theorem pair1235 : RangePair 1235 1236 :=
  onePair 1235 (pair_covered ret_all_complete scope ranks1235 linked (by decide +kernel) 1235 22 (by decide)
    rows1235 rows2266 actual1235 actual2266 refl1235 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1235))

private theorem pair1236 : RangePair 1236 1237 :=
  onePair 1236 (pair_covered ret_all_complete scope ranks1236 linked (by decide +kernel) 1236 22 (by decide)
    rows1236 rows2265 actual1236 actual2265 refl1236 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1236))

private theorem pair1237 : RangePair 1237 1238 :=
  onePair 1237 (pair_covered ret_all_complete scope ranks1237 linked (by decide +kernel) 1237 22 (by decide)
    rows1237 rows2264 actual1237 actual2264 refl1237 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1237))

private theorem pair1238 : RangePair 1238 1239 :=
  onePair 1238 (pair_covered ret_all_complete scope ranks1238 linked (by decide +kernel) 1238 22 (by decide)
    rows1238 rows2263 actual1238 actual2263 refl1238 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1238))

private theorem pair1239 : RangePair 1239 1240 :=
  onePair 1239 (pair_covered ret_all_complete scope ranks1239 linked (by decide +kernel) 1239 22 (by decide)
    rows1239 rows2262 actual1239 actual2262 refl1239 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1239))

private theorem pair1240 : RangePair 1240 1241 :=
  onePair 1240 (pair_covered ret_all_complete scope ranks1240 linked (by decide +kernel) 1240 22 (by decide)
    rows1240 rows2261 actual1240 actual2261 refl1240 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1240))

private theorem pair1241 : RangePair 1241 1242 :=
  onePair 1241 (pair_covered ret_all_complete scope ranks1241 linked (by decide +kernel) 1241 22 (by decide)
    rows1241 rows2260 actual1241 actual2260 refl1241 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1241))

private theorem pair1242 : RangePair 1242 1243 :=
  onePair 1242 (pair_covered ret_all_complete scope ranks1242 linked (by decide +kernel) 1242 22 (by decide)
    rows1242 rows2259 actual1242 actual2259 refl1242 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1242))

private theorem pair1243 : RangePair 1243 1244 :=
  onePair 1243 (pair_covered ret_all_complete scope ranks1243 linked (by decide +kernel) 1243 22 (by decide)
    rows1243 rows2258 actual1243 actual2258 refl1243 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1243))

private theorem pair1244 : RangePair 1244 1245 :=
  onePair 1244 (pair_covered ret_all_complete scope ranks1244 linked (by decide +kernel) 1244 22 (by decide)
    rows1244 rows2257 actual1244 actual2257 refl1244 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1244))

private theorem pair1245 : RangePair 1245 1246 :=
  onePair 1245 (pair_covered ret_all_complete scope ranks1245 linked (by decide +kernel) 1245 22 (by decide)
    rows1245 rows2256 actual1245 actual2256 refl1245 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1245))

private theorem pair1246 : RangePair 1246 1247 :=
  onePair 1246 (pair_covered ret_all_complete scope ranks1246 linked (by decide +kernel) 1246 22 (by decide)
    rows1246 rows2255 actual1246 actual2255 refl1246 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1246))

private theorem pair1247 : RangePair 1247 1248 :=
  onePair 1247 (pair_covered ret_all_complete scope ranks1247 linked (by decide +kernel) 1247 22 (by decide)
    rows1247 rows2254 actual1247 actual2254 refl1247 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1247))

private theorem pair1248 : RangePair 1248 1249 :=
  onePair 1248 (pair_covered ret_all_complete scope ranks1248 linked (by decide +kernel) 1248 22 (by decide)
    rows1248 rows2253 actual1248 actual2253 refl1248 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1248))

theorem complete : RangePair 1228 1249 := 
  (joinPair (joinPair (joinPair (joinPair pair1228 pair1229) (joinPair pair1230 (joinPair pair1231 pair1232))) (joinPair (joinPair pair1233 pair1234) (joinPair pair1235 (joinPair pair1236 pair1237)))) (joinPair (joinPair (joinPair pair1238 pair1239) (joinPair pair1240 (joinPair pair1241 pair1242))) (joinPair (joinPair pair1243 (joinPair pair1244 pair1245)) (joinPair pair1246 (joinPair pair1247 pair1248)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1228_1249
