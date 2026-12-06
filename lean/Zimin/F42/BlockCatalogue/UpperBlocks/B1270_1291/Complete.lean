import Zimin.F42.BlockCatalogue.UpperBlocks.B1270_1291.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1270_1291
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk20992 {r : LabelGraph.Row} (h : r ∈ r020992) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk21120 {r : LabelGraph.Row} (h : r ∈ r021120) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk21248 {r : LabelGraph.Row} (h : r ∈ r021248) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk34432 {r : LabelGraph.Row} (h : r ∈ r034432) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34560 {r : LabelGraph.Row} (h : r ∈ r034560) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34688 {r : LabelGraph.Row} (h : r ∈ r034688) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34816 {r : LabelGraph.Row} (h : r ∈ r034816) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1270 : rows1270 = (r020992.drop 4).take 15 := by decide +kernel
theorem actual1270 (r : LabelGraph.Row) (hr : r ∈ rows1270) : r ∈ blockRows := by
  rw [src1270] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1271 : rows1271 = (r020992.drop 19).take 12 := by decide +kernel
theorem actual1271 (r : LabelGraph.Row) (hr : r ∈ rows1271) : r ∈ blockRows := by
  rw [src1271] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1272 : rows1272 = (r020992.drop 31).take 18 := by decide +kernel
theorem actual1272 (r : LabelGraph.Row) (hr : r ∈ rows1272) : r ∈ blockRows := by
  rw [src1272] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1273 : rows1273 = (r020992.drop 49).take 15 := by decide +kernel
theorem actual1273 (r : LabelGraph.Row) (hr : r ∈ rows1273) : r ∈ blockRows := by
  rw [src1273] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1274 : rows1274 = (r020992.drop 64).take 11 := by decide +kernel
theorem actual1274 (r : LabelGraph.Row) (hr : r ∈ rows1274) : r ∈ blockRows := by
  rw [src1274] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1275 : rows1275 = (r020992.drop 75).take 15 := by decide +kernel
theorem actual1275 (r : LabelGraph.Row) (hr : r ∈ rows1275) : r ∈ blockRows := by
  rw [src1275] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1276 : rows1276 = (r020992.drop 90).take 12 := by decide +kernel
theorem actual1276 (r : LabelGraph.Row) (hr : r ∈ rows1276) : r ∈ blockRows := by
  rw [src1276] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1277 : rows1277 = (r020992.drop 102).take 15 := by decide +kernel
theorem actual1277 (r : LabelGraph.Row) (hr : r ∈ rows1277) : r ∈ blockRows := by
  rw [src1277] at hr
  exact chunk20992 (mem_slice rfl hr)

private theorem src1278 : rows1278 = (r020992.drop 117).take 11 ++ (r021120.drop 0).take 4 := by decide +kernel
theorem actual1278 (r : LabelGraph.Row) (hr : r ∈ rows1278) : r ∈ blockRows := by
  rw [src1278] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20992 (mem_slice rfl h)) (fun h => chunk21120 (mem_slice rfl h))

private theorem src1279 : rows1279 = (r021120.drop 4).take 15 := by decide +kernel
theorem actual1279 (r : LabelGraph.Row) (hr : r ∈ rows1279) : r ∈ blockRows := by
  rw [src1279] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1280 : rows1280 = (r021120.drop 19).take 15 := by decide +kernel
theorem actual1280 (r : LabelGraph.Row) (hr : r ∈ rows1280) : r ∈ blockRows := by
  rw [src1280] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1281 : rows1281 = (r021120.drop 34).take 11 := by decide +kernel
theorem actual1281 (r : LabelGraph.Row) (hr : r ∈ rows1281) : r ∈ blockRows := by
  rw [src1281] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1282 : rows1282 = (r021120.drop 45).take 17 := by decide +kernel
theorem actual1282 (r : LabelGraph.Row) (hr : r ∈ rows1282) : r ∈ blockRows := by
  rw [src1282] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1283 : rows1283 = (r021120.drop 62).take 15 := by decide +kernel
theorem actual1283 (r : LabelGraph.Row) (hr : r ∈ rows1283) : r ∈ blockRows := by
  rw [src1283] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1284 : rows1284 = (r021120.drop 77).take 15 := by decide +kernel
theorem actual1284 (r : LabelGraph.Row) (hr : r ∈ rows1284) : r ∈ blockRows := by
  rw [src1284] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1285 : rows1285 = (r021120.drop 92).take 15 := by decide +kernel
theorem actual1285 (r : LabelGraph.Row) (hr : r ∈ rows1285) : r ∈ blockRows := by
  rw [src1285] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1286 : rows1286 = (r021120.drop 107).take 15 := by decide +kernel
theorem actual1286 (r : LabelGraph.Row) (hr : r ∈ rows1286) : r ∈ blockRows := by
  rw [src1286] at hr
  exact chunk21120 (mem_slice rfl hr)

private theorem src1287 : rows1287 = (r021120.drop 122).take 6 ++ (r021248.drop 0).take 5 := by decide +kernel
theorem actual1287 (r : LabelGraph.Row) (hr : r ∈ rows1287) : r ∈ blockRows := by
  rw [src1287] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk21120 (mem_slice rfl h)) (fun h => chunk21248 (mem_slice rfl h))

private theorem src1288 : rows1288 = (r021248.drop 5).take 12 := by decide +kernel
theorem actual1288 (r : LabelGraph.Row) (hr : r ∈ rows1288) : r ∈ blockRows := by
  rw [src1288] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src1289 : rows1289 = (r021248.drop 17).take 15 := by decide +kernel
theorem actual1289 (r : LabelGraph.Row) (hr : r ∈ rows1289) : r ∈ blockRows := by
  rw [src1289] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src1290 : rows1290 = (r021248.drop 32).take 15 := by decide +kernel
theorem actual1290 (r : LabelGraph.Row) (hr : r ∈ rows1290) : r ∈ blockRows := by
  rw [src1290] at hr
  exact chunk21248 (mem_slice rfl hr)

private theorem src2211 : rows2211 = (r034432.drop 87).take 15 := by decide +kernel
theorem actual2211 (r : LabelGraph.Row) (hr : r ∈ rows2211) : r ∈ blockRows := by
  rw [src2211] at hr
  exact chunk34432 (mem_slice rfl hr)

private theorem src2212 : rows2212 = (r034432.drop 102).take 15 := by decide +kernel
theorem actual2212 (r : LabelGraph.Row) (hr : r ∈ rows2212) : r ∈ blockRows := by
  rw [src2212] at hr
  exact chunk34432 (mem_slice rfl hr)

private theorem src2213 : rows2213 = (r034432.drop 117).take 11 ++ (r034560.drop 0).take 1 := by decide +kernel
theorem actual2213 (r : LabelGraph.Row) (hr : r ∈ rows2213) : r ∈ blockRows := by
  rw [src2213] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk34432 (mem_slice rfl h)) (fun h => chunk34560 (mem_slice rfl h))

private theorem src2214 : rows2214 = (r034560.drop 1).take 11 := by decide +kernel
theorem actual2214 (r : LabelGraph.Row) (hr : r ∈ rows2214) : r ∈ blockRows := by
  rw [src2214] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2215 : rows2215 = (r034560.drop 12).take 15 := by decide +kernel
theorem actual2215 (r : LabelGraph.Row) (hr : r ∈ rows2215) : r ∈ blockRows := by
  rw [src2215] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2216 : rows2216 = (r034560.drop 27).take 15 := by decide +kernel
theorem actual2216 (r : LabelGraph.Row) (hr : r ∈ rows2216) : r ∈ blockRows := by
  rw [src2216] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2217 : rows2217 = (r034560.drop 42).take 15 := by decide +kernel
theorem actual2217 (r : LabelGraph.Row) (hr : r ∈ rows2217) : r ∈ blockRows := by
  rw [src2217] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2218 : rows2218 = (r034560.drop 57).take 15 := by decide +kernel
theorem actual2218 (r : LabelGraph.Row) (hr : r ∈ rows2218) : r ∈ blockRows := by
  rw [src2218] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2219 : rows2219 = (r034560.drop 72).take 17 := by decide +kernel
theorem actual2219 (r : LabelGraph.Row) (hr : r ∈ rows2219) : r ∈ blockRows := by
  rw [src2219] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2220 : rows2220 = (r034560.drop 89).take 11 := by decide +kernel
theorem actual2220 (r : LabelGraph.Row) (hr : r ∈ rows2220) : r ∈ blockRows := by
  rw [src2220] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2221 : rows2221 = (r034560.drop 100).take 15 := by decide +kernel
theorem actual2221 (r : LabelGraph.Row) (hr : r ∈ rows2221) : r ∈ blockRows := by
  rw [src2221] at hr
  exact chunk34560 (mem_slice rfl hr)

private theorem src2222 : rows2222 = (r034560.drop 115).take 13 ++ (r034688.drop 0).take 2 := by decide +kernel
theorem actual2222 (r : LabelGraph.Row) (hr : r ∈ rows2222) : r ∈ blockRows := by
  rw [src2222] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk34560 (mem_slice rfl h)) (fun h => chunk34688 (mem_slice rfl h))

private theorem src2223 : rows2223 = (r034688.drop 2).take 15 := by decide +kernel
theorem actual2223 (r : LabelGraph.Row) (hr : r ∈ rows2223) : r ∈ blockRows := by
  rw [src2223] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2224 : rows2224 = (r034688.drop 17).take 15 := by decide +kernel
theorem actual2224 (r : LabelGraph.Row) (hr : r ∈ rows2224) : r ∈ blockRows := by
  rw [src2224] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2225 : rows2225 = (r034688.drop 32).take 12 := by decide +kernel
theorem actual2225 (r : LabelGraph.Row) (hr : r ∈ rows2225) : r ∈ blockRows := by
  rw [src2225] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2226 : rows2226 = (r034688.drop 44).take 15 := by decide +kernel
theorem actual2226 (r : LabelGraph.Row) (hr : r ∈ rows2226) : r ∈ blockRows := by
  rw [src2226] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2227 : rows2227 = (r034688.drop 59).take 11 := by decide +kernel
theorem actual2227 (r : LabelGraph.Row) (hr : r ∈ rows2227) : r ∈ blockRows := by
  rw [src2227] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2228 : rows2228 = (r034688.drop 70).take 15 := by decide +kernel
theorem actual2228 (r : LabelGraph.Row) (hr : r ∈ rows2228) : r ∈ blockRows := by
  rw [src2228] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2229 : rows2229 = (r034688.drop 85).take 18 := by decide +kernel
theorem actual2229 (r : LabelGraph.Row) (hr : r ∈ rows2229) : r ∈ blockRows := by
  rw [src2229] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2230 : rows2230 = (r034688.drop 103).take 12 := by decide +kernel
theorem actual2230 (r : LabelGraph.Row) (hr : r ∈ rows2230) : r ∈ blockRows := by
  rw [src2230] at hr
  exact chunk34688 (mem_slice rfl hr)

private theorem src2231 : rows2231 = (r034688.drop 115).take 13 ++ (r034816.drop 0).take 2 := by decide +kernel
theorem actual2231 (r : LabelGraph.Row) (hr : r ∈ rows2231) : r ∈ blockRows := by
  rw [src2231] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk34688 (mem_slice rfl h)) (fun h => chunk34816 (mem_slice rfl h))

theorem refl1270 : ∀ r ∈ rows1270, ∃ q ∈ rows2231, MirrorRow r q :=
  reflectRow_reached rows1270 rows2231 (by decide +kernel)

theorem refl1271 : ∀ r ∈ rows1271, ∃ q ∈ rows2230, MirrorRow r q :=
  reflectRow_reached rows1271 rows2230 (by decide +kernel)

theorem refl1272 : ∀ r ∈ rows1272, ∃ q ∈ rows2229, MirrorRow r q :=
  reflectRow_reached rows1272 rows2229 (by decide +kernel)

theorem refl1273 : ∀ r ∈ rows1273, ∃ q ∈ rows2228, MirrorRow r q :=
  reflectRow_reached rows1273 rows2228 (by decide +kernel)

theorem refl1274 : ∀ r ∈ rows1274, ∃ q ∈ rows2227, MirrorRow r q :=
  reflectRow_reached rows1274 rows2227 (by decide +kernel)

theorem refl1275 : ∀ r ∈ rows1275, ∃ q ∈ rows2226, MirrorRow r q :=
  reflectRow_reached rows1275 rows2226 (by decide +kernel)

theorem refl1276 : ∀ r ∈ rows1276, ∃ q ∈ rows2225, MirrorRow r q :=
  reflectRow_reached rows1276 rows2225 (by decide +kernel)

theorem refl1277 : ∀ r ∈ rows1277, ∃ q ∈ rows2224, MirrorRow r q :=
  reflectRow_reached rows1277 rows2224 (by decide +kernel)

theorem refl1278 : ∀ r ∈ rows1278, ∃ q ∈ rows2223, MirrorRow r q :=
  reflectRow_reached rows1278 rows2223 (by decide +kernel)

theorem refl1279 : ∀ r ∈ rows1279, ∃ q ∈ rows2222, MirrorRow r q :=
  reflectRow_reached rows1279 rows2222 (by decide +kernel)

theorem refl1280 : ∀ r ∈ rows1280, ∃ q ∈ rows2221, MirrorRow r q :=
  reflectRow_reached rows1280 rows2221 (by decide +kernel)

theorem refl1281 : ∀ r ∈ rows1281, ∃ q ∈ rows2220, MirrorRow r q :=
  reflectRow_reached rows1281 rows2220 (by decide +kernel)

theorem refl1282 : ∀ r ∈ rows1282, ∃ q ∈ rows2219, MirrorRow r q :=
  reflectRow_reached rows1282 rows2219 (by decide +kernel)

theorem refl1283 : ∀ r ∈ rows1283, ∃ q ∈ rows2218, MirrorRow r q :=
  reflectRow_reached rows1283 rows2218 (by decide +kernel)

theorem refl1284 : ∀ r ∈ rows1284, ∃ q ∈ rows2217, MirrorRow r q :=
  reflectRow_reached rows1284 rows2217 (by decide +kernel)

theorem refl1285 : ∀ r ∈ rows1285, ∃ q ∈ rows2216, MirrorRow r q :=
  reflectRow_reached rows1285 rows2216 (by decide +kernel)

theorem refl1286 : ∀ r ∈ rows1286, ∃ q ∈ rows2215, MirrorRow r q :=
  reflectRow_reached rows1286 rows2215 (by decide +kernel)

theorem refl1287 : ∀ r ∈ rows1287, ∃ q ∈ rows2214, MirrorRow r q :=
  reflectRow_reached rows1287 rows2214 (by decide +kernel)

theorem refl1288 : ∀ r ∈ rows1288, ∃ q ∈ rows2213, MirrorRow r q :=
  reflectRow_reached rows1288 rows2213 (by decide +kernel)

theorem refl1289 : ∀ r ∈ rows1289, ∃ q ∈ rows2212, MirrorRow r q :=
  reflectRow_reached rows1289 rows2212 (by decide +kernel)

theorem refl1290 : ∀ r ∈ rows1290, ∃ q ∈ rows2211, MirrorRow r q :=
  reflectRow_reached rows1290 rows2211 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1270 : RangePair 1270 1271 :=
  onePair 1270 (pair_covered ret_all_complete scope ranks1270 linked (by decide +kernel) 1270 22 (by decide)
    rows1270 rows2231 actual1270 actual2231 refl1270 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1270))

private theorem pair1271 : RangePair 1271 1272 :=
  onePair 1271 (pair_covered ret_all_complete scope ranks1271 linked (by decide +kernel) 1271 22 (by decide)
    rows1271 rows2230 actual1271 actual2230 refl1271 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1271))

private theorem pair1272 : RangePair 1272 1273 :=
  onePair 1272 (pair_covered ret_all_complete scope ranks1272 linked (by decide +kernel) 1272 22 (by decide)
    rows1272 rows2229 actual1272 actual2229 refl1272 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1272))

private theorem pair1273 : RangePair 1273 1274 :=
  onePair 1273 (pair_covered ret_all_complete scope ranks1273 linked (by decide +kernel) 1273 22 (by decide)
    rows1273 rows2228 actual1273 actual2228 refl1273 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1273))

private theorem pair1274 : RangePair 1274 1275 :=
  onePair 1274 (pair_covered ret_all_complete scope ranks1274 linked (by decide +kernel) 1274 22 (by decide)
    rows1274 rows2227 actual1274 actual2227 refl1274 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1274))

private theorem pair1275 : RangePair 1275 1276 :=
  onePair 1275 (pair_covered ret_all_complete scope ranks1275 linked (by decide +kernel) 1275 22 (by decide)
    rows1275 rows2226 actual1275 actual2226 refl1275 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1275))

private theorem pair1276 : RangePair 1276 1277 :=
  onePair 1276 (pair_covered ret_all_complete scope ranks1276 linked (by decide +kernel) 1276 22 (by decide)
    rows1276 rows2225 actual1276 actual2225 refl1276 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1276))

private theorem pair1277 : RangePair 1277 1278 :=
  onePair 1277 (pair_covered ret_all_complete scope ranks1277 linked (by decide +kernel) 1277 22 (by decide)
    rows1277 rows2224 actual1277 actual2224 refl1277 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1277))

private theorem pair1278 : RangePair 1278 1279 :=
  onePair 1278 (pair_covered ret_all_complete scope ranks1278 linked (by decide +kernel) 1278 22 (by decide)
    rows1278 rows2223 actual1278 actual2223 refl1278 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1278))

private theorem pair1279 : RangePair 1279 1280 :=
  onePair 1279 (pair_covered ret_all_complete scope ranks1279 linked (by decide +kernel) 1279 22 (by decide)
    rows1279 rows2222 actual1279 actual2222 refl1279 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1279))

private theorem pair1280 : RangePair 1280 1281 :=
  onePair 1280 (pair_covered ret_all_complete scope ranks1280 linked (by decide +kernel) 1280 22 (by decide)
    rows1280 rows2221 actual1280 actual2221 refl1280 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1280))

private theorem pair1281 : RangePair 1281 1282 :=
  onePair 1281 (pair_covered ret_all_complete scope ranks1281 linked (by decide +kernel) 1281 22 (by decide)
    rows1281 rows2220 actual1281 actual2220 refl1281 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1281))

private theorem pair1282 : RangePair 1282 1283 :=
  onePair 1282 (pair_covered ret_all_complete scope ranks1282 linked (by decide +kernel) 1282 22 (by decide)
    rows1282 rows2219 actual1282 actual2219 refl1282 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1282))

private theorem pair1283 : RangePair 1283 1284 :=
  onePair 1283 (pair_covered ret_all_complete scope ranks1283 linked (by decide +kernel) 1283 22 (by decide)
    rows1283 rows2218 actual1283 actual2218 refl1283 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1283))

private theorem pair1284 : RangePair 1284 1285 :=
  onePair 1284 (pair_covered ret_all_complete scope ranks1284 linked (by decide +kernel) 1284 22 (by decide)
    rows1284 rows2217 actual1284 actual2217 refl1284 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1284))

private theorem pair1285 : RangePair 1285 1286 :=
  onePair 1285 (pair_covered ret_all_complete scope ranks1285 linked (by decide +kernel) 1285 22 (by decide)
    rows1285 rows2216 actual1285 actual2216 refl1285 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1285))

private theorem pair1286 : RangePair 1286 1287 :=
  onePair 1286 (pair_covered ret_all_complete scope ranks1286 linked (by decide +kernel) 1286 22 (by decide)
    rows1286 rows2215 actual1286 actual2215 refl1286 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1286))

private theorem pair1287 : RangePair 1287 1288 :=
  onePair 1287 (pair_covered ret_all_complete scope ranks1287 linked (by decide +kernel) 1287 22 (by decide)
    rows1287 rows2214 actual1287 actual2214 refl1287 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1287))

private theorem pair1288 : RangePair 1288 1289 :=
  onePair 1288 (pair_covered ret_all_complete scope ranks1288 linked (by decide +kernel) 1288 22 (by decide)
    rows1288 rows2213 actual1288 actual2213 refl1288 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1288))

private theorem pair1289 : RangePair 1289 1290 :=
  onePair 1289 (pair_covered ret_all_complete scope ranks1289 linked (by decide +kernel) 1289 22 (by decide)
    rows1289 rows2212 actual1289 actual2212 refl1289 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1289))

private theorem pair1290 : RangePair 1290 1291 :=
  onePair 1290 (pair_covered ret_all_complete scope ranks1290 linked (by decide +kernel) 1290 22 (by decide)
    rows1290 rows2211 actual1290 actual2211 refl1290 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1290))

theorem complete : RangePair 1270 1291 := 
  (joinPair (joinPair (joinPair (joinPair pair1270 pair1271) (joinPair pair1272 (joinPair pair1273 pair1274))) (joinPair (joinPair pair1275 pair1276) (joinPair pair1277 (joinPair pair1278 pair1279)))) (joinPair (joinPair (joinPair pair1280 pair1281) (joinPair pair1282 (joinPair pair1283 pair1284))) (joinPair (joinPair pair1285 (joinPair pair1286 pair1287)) (joinPair pair1288 (joinPair pair1289 pair1290)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1270_1291
