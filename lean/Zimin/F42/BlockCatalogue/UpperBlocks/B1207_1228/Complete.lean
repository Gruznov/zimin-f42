import Zimin.F42.BlockCatalogue.UpperBlocks.B1207_1228.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1207_1228
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk20096 {r : LabelGraph.Row} (h : r ∈ r020096) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk20224 {r : LabelGraph.Row} (h : r ∈ r020224) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk20352 {r : LabelGraph.Row} (h : r ∈ r020352) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk35328 {r : LabelGraph.Row} (h : r ∈ r035328) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35456 {r : LabelGraph.Row} (h : r ∈ r035456) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35584 {r : LabelGraph.Row} (h : r ∈ r035584) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35712 {r : LabelGraph.Row} (h : r ∈ r035712) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1207 : rows1207 = (r020096.drop 5).take 15 := by decide +kernel
theorem actual1207 (r : LabelGraph.Row) (hr : r ∈ rows1207) : r ∈ blockRows := by
  rw [src1207] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1208 : rows1208 = (r020096.drop 20).take 12 := by decide +kernel
theorem actual1208 (r : LabelGraph.Row) (hr : r ∈ rows1208) : r ∈ blockRows := by
  rw [src1208] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1209 : rows1209 = (r020096.drop 32).take 18 := by decide +kernel
theorem actual1209 (r : LabelGraph.Row) (hr : r ∈ rows1209) : r ∈ blockRows := by
  rw [src1209] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1210 : rows1210 = (r020096.drop 50).take 15 := by decide +kernel
theorem actual1210 (r : LabelGraph.Row) (hr : r ∈ rows1210) : r ∈ blockRows := by
  rw [src1210] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1211 : rows1211 = (r020096.drop 65).take 11 := by decide +kernel
theorem actual1211 (r : LabelGraph.Row) (hr : r ∈ rows1211) : r ∈ blockRows := by
  rw [src1211] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1212 : rows1212 = (r020096.drop 76).take 15 := by decide +kernel
theorem actual1212 (r : LabelGraph.Row) (hr : r ∈ rows1212) : r ∈ blockRows := by
  rw [src1212] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1213 : rows1213 = (r020096.drop 91).take 12 := by decide +kernel
theorem actual1213 (r : LabelGraph.Row) (hr : r ∈ rows1213) : r ∈ blockRows := by
  rw [src1213] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1214 : rows1214 = (r020096.drop 103).take 15 := by decide +kernel
theorem actual1214 (r : LabelGraph.Row) (hr : r ∈ rows1214) : r ∈ blockRows := by
  rw [src1214] at hr
  exact chunk20096 (mem_slice rfl hr)

private theorem src1215 : rows1215 = (r020096.drop 118).take 10 ++ (r020224.drop 0).take 5 := by decide +kernel
theorem actual1215 (r : LabelGraph.Row) (hr : r ∈ rows1215) : r ∈ blockRows := by
  rw [src1215] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20096 (mem_slice rfl h)) (fun h => chunk20224 (mem_slice rfl h))

private theorem src1216 : rows1216 = (r020224.drop 5).take 15 := by decide +kernel
theorem actual1216 (r : LabelGraph.Row) (hr : r ∈ rows1216) : r ∈ blockRows := by
  rw [src1216] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1217 : rows1217 = (r020224.drop 20).take 15 := by decide +kernel
theorem actual1217 (r : LabelGraph.Row) (hr : r ∈ rows1217) : r ∈ blockRows := by
  rw [src1217] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1218 : rows1218 = (r020224.drop 35).take 11 := by decide +kernel
theorem actual1218 (r : LabelGraph.Row) (hr : r ∈ rows1218) : r ∈ blockRows := by
  rw [src1218] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1219 : rows1219 = (r020224.drop 46).take 17 := by decide +kernel
theorem actual1219 (r : LabelGraph.Row) (hr : r ∈ rows1219) : r ∈ blockRows := by
  rw [src1219] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1220 : rows1220 = (r020224.drop 63).take 15 := by decide +kernel
theorem actual1220 (r : LabelGraph.Row) (hr : r ∈ rows1220) : r ∈ blockRows := by
  rw [src1220] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1221 : rows1221 = (r020224.drop 78).take 15 := by decide +kernel
theorem actual1221 (r : LabelGraph.Row) (hr : r ∈ rows1221) : r ∈ blockRows := by
  rw [src1221] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1222 : rows1222 = (r020224.drop 93).take 15 := by decide +kernel
theorem actual1222 (r : LabelGraph.Row) (hr : r ∈ rows1222) : r ∈ blockRows := by
  rw [src1222] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1223 : rows1223 = (r020224.drop 108).take 15 := by decide +kernel
theorem actual1223 (r : LabelGraph.Row) (hr : r ∈ rows1223) : r ∈ blockRows := by
  rw [src1223] at hr
  exact chunk20224 (mem_slice rfl hr)

private theorem src1224 : rows1224 = (r020224.drop 123).take 5 ++ (r020352.drop 0).take 6 := by decide +kernel
theorem actual1224 (r : LabelGraph.Row) (hr : r ∈ rows1224) : r ∈ blockRows := by
  rw [src1224] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20224 (mem_slice rfl h)) (fun h => chunk20352 (mem_slice rfl h))

private theorem src1225 : rows1225 = (r020352.drop 6).take 12 := by decide +kernel
theorem actual1225 (r : LabelGraph.Row) (hr : r ∈ rows1225) : r ∈ blockRows := by
  rw [src1225] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src1226 : rows1226 = (r020352.drop 18).take 15 := by decide +kernel
theorem actual1226 (r : LabelGraph.Row) (hr : r ∈ rows1226) : r ∈ blockRows := by
  rw [src1226] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src1227 : rows1227 = (r020352.drop 33).take 15 := by decide +kernel
theorem actual1227 (r : LabelGraph.Row) (hr : r ∈ rows1227) : r ∈ blockRows := by
  rw [src1227] at hr
  exact chunk20352 (mem_slice rfl hr)

private theorem src2274 : rows2274 = (r035328.drop 86).take 15 := by decide +kernel
theorem actual2274 (r : LabelGraph.Row) (hr : r ∈ rows2274) : r ∈ blockRows := by
  rw [src2274] at hr
  exact chunk35328 (mem_slice rfl hr)

private theorem src2275 : rows2275 = (r035328.drop 101).take 15 := by decide +kernel
theorem actual2275 (r : LabelGraph.Row) (hr : r ∈ rows2275) : r ∈ blockRows := by
  rw [src2275] at hr
  exact chunk35328 (mem_slice rfl hr)

private theorem src2276 : rows2276 = (r035328.drop 116).take 12 := by decide +kernel
theorem actual2276 (r : LabelGraph.Row) (hr : r ∈ rows2276) : r ∈ blockRows := by
  rw [src2276] at hr
  exact chunk35328 (mem_slice rfl hr)

private theorem src2277 : rows2277 = (r035456.drop 0).take 11 := by decide +kernel
theorem actual2277 (r : LabelGraph.Row) (hr : r ∈ rows2277) : r ∈ blockRows := by
  rw [src2277] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2278 : rows2278 = (r035456.drop 11).take 15 := by decide +kernel
theorem actual2278 (r : LabelGraph.Row) (hr : r ∈ rows2278) : r ∈ blockRows := by
  rw [src2278] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2279 : rows2279 = (r035456.drop 26).take 15 := by decide +kernel
theorem actual2279 (r : LabelGraph.Row) (hr : r ∈ rows2279) : r ∈ blockRows := by
  rw [src2279] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2280 : rows2280 = (r035456.drop 41).take 15 := by decide +kernel
theorem actual2280 (r : LabelGraph.Row) (hr : r ∈ rows2280) : r ∈ blockRows := by
  rw [src2280] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2281 : rows2281 = (r035456.drop 56).take 15 := by decide +kernel
theorem actual2281 (r : LabelGraph.Row) (hr : r ∈ rows2281) : r ∈ blockRows := by
  rw [src2281] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2282 : rows2282 = (r035456.drop 71).take 17 := by decide +kernel
theorem actual2282 (r : LabelGraph.Row) (hr : r ∈ rows2282) : r ∈ blockRows := by
  rw [src2282] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2283 : rows2283 = (r035456.drop 88).take 11 := by decide +kernel
theorem actual2283 (r : LabelGraph.Row) (hr : r ∈ rows2283) : r ∈ blockRows := by
  rw [src2283] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2284 : rows2284 = (r035456.drop 99).take 15 := by decide +kernel
theorem actual2284 (r : LabelGraph.Row) (hr : r ∈ rows2284) : r ∈ blockRows := by
  rw [src2284] at hr
  exact chunk35456 (mem_slice rfl hr)

private theorem src2285 : rows2285 = (r035456.drop 114).take 14 ++ (r035584.drop 0).take 1 := by decide +kernel
theorem actual2285 (r : LabelGraph.Row) (hr : r ∈ rows2285) : r ∈ blockRows := by
  rw [src2285] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk35456 (mem_slice rfl h)) (fun h => chunk35584 (mem_slice rfl h))

private theorem src2286 : rows2286 = (r035584.drop 1).take 15 := by decide +kernel
theorem actual2286 (r : LabelGraph.Row) (hr : r ∈ rows2286) : r ∈ blockRows := by
  rw [src2286] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2287 : rows2287 = (r035584.drop 16).take 15 := by decide +kernel
theorem actual2287 (r : LabelGraph.Row) (hr : r ∈ rows2287) : r ∈ blockRows := by
  rw [src2287] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2288 : rows2288 = (r035584.drop 31).take 12 := by decide +kernel
theorem actual2288 (r : LabelGraph.Row) (hr : r ∈ rows2288) : r ∈ blockRows := by
  rw [src2288] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2289 : rows2289 = (r035584.drop 43).take 15 := by decide +kernel
theorem actual2289 (r : LabelGraph.Row) (hr : r ∈ rows2289) : r ∈ blockRows := by
  rw [src2289] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2290 : rows2290 = (r035584.drop 58).take 11 := by decide +kernel
theorem actual2290 (r : LabelGraph.Row) (hr : r ∈ rows2290) : r ∈ blockRows := by
  rw [src2290] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2291 : rows2291 = (r035584.drop 69).take 15 := by decide +kernel
theorem actual2291 (r : LabelGraph.Row) (hr : r ∈ rows2291) : r ∈ blockRows := by
  rw [src2291] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2292 : rows2292 = (r035584.drop 84).take 18 := by decide +kernel
theorem actual2292 (r : LabelGraph.Row) (hr : r ∈ rows2292) : r ∈ blockRows := by
  rw [src2292] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2293 : rows2293 = (r035584.drop 102).take 12 := by decide +kernel
theorem actual2293 (r : LabelGraph.Row) (hr : r ∈ rows2293) : r ∈ blockRows := by
  rw [src2293] at hr
  exact chunk35584 (mem_slice rfl hr)

private theorem src2294 : rows2294 = (r035584.drop 114).take 14 ++ (r035712.drop 0).take 1 := by decide +kernel
theorem actual2294 (r : LabelGraph.Row) (hr : r ∈ rows2294) : r ∈ blockRows := by
  rw [src2294] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk35584 (mem_slice rfl h)) (fun h => chunk35712 (mem_slice rfl h))

theorem refl1207 : ∀ r ∈ rows1207, ∃ q ∈ rows2294, MirrorRow r q :=
  reflectRow_reached rows1207 rows2294 (by decide +kernel)

theorem refl1208 : ∀ r ∈ rows1208, ∃ q ∈ rows2293, MirrorRow r q :=
  reflectRow_reached rows1208 rows2293 (by decide +kernel)

theorem refl1209 : ∀ r ∈ rows1209, ∃ q ∈ rows2292, MirrorRow r q :=
  reflectRow_reached rows1209 rows2292 (by decide +kernel)

theorem refl1210 : ∀ r ∈ rows1210, ∃ q ∈ rows2291, MirrorRow r q :=
  reflectRow_reached rows1210 rows2291 (by decide +kernel)

theorem refl1211 : ∀ r ∈ rows1211, ∃ q ∈ rows2290, MirrorRow r q :=
  reflectRow_reached rows1211 rows2290 (by decide +kernel)

theorem refl1212 : ∀ r ∈ rows1212, ∃ q ∈ rows2289, MirrorRow r q :=
  reflectRow_reached rows1212 rows2289 (by decide +kernel)

theorem refl1213 : ∀ r ∈ rows1213, ∃ q ∈ rows2288, MirrorRow r q :=
  reflectRow_reached rows1213 rows2288 (by decide +kernel)

theorem refl1214 : ∀ r ∈ rows1214, ∃ q ∈ rows2287, MirrorRow r q :=
  reflectRow_reached rows1214 rows2287 (by decide +kernel)

theorem refl1215 : ∀ r ∈ rows1215, ∃ q ∈ rows2286, MirrorRow r q :=
  reflectRow_reached rows1215 rows2286 (by decide +kernel)

theorem refl1216 : ∀ r ∈ rows1216, ∃ q ∈ rows2285, MirrorRow r q :=
  reflectRow_reached rows1216 rows2285 (by decide +kernel)

theorem refl1217 : ∀ r ∈ rows1217, ∃ q ∈ rows2284, MirrorRow r q :=
  reflectRow_reached rows1217 rows2284 (by decide +kernel)

theorem refl1218 : ∀ r ∈ rows1218, ∃ q ∈ rows2283, MirrorRow r q :=
  reflectRow_reached rows1218 rows2283 (by decide +kernel)

theorem refl1219 : ∀ r ∈ rows1219, ∃ q ∈ rows2282, MirrorRow r q :=
  reflectRow_reached rows1219 rows2282 (by decide +kernel)

theorem refl1220 : ∀ r ∈ rows1220, ∃ q ∈ rows2281, MirrorRow r q :=
  reflectRow_reached rows1220 rows2281 (by decide +kernel)

theorem refl1221 : ∀ r ∈ rows1221, ∃ q ∈ rows2280, MirrorRow r q :=
  reflectRow_reached rows1221 rows2280 (by decide +kernel)

theorem refl1222 : ∀ r ∈ rows1222, ∃ q ∈ rows2279, MirrorRow r q :=
  reflectRow_reached rows1222 rows2279 (by decide +kernel)

theorem refl1223 : ∀ r ∈ rows1223, ∃ q ∈ rows2278, MirrorRow r q :=
  reflectRow_reached rows1223 rows2278 (by decide +kernel)

theorem refl1224 : ∀ r ∈ rows1224, ∃ q ∈ rows2277, MirrorRow r q :=
  reflectRow_reached rows1224 rows2277 (by decide +kernel)

theorem refl1225 : ∀ r ∈ rows1225, ∃ q ∈ rows2276, MirrorRow r q :=
  reflectRow_reached rows1225 rows2276 (by decide +kernel)

theorem refl1226 : ∀ r ∈ rows1226, ∃ q ∈ rows2275, MirrorRow r q :=
  reflectRow_reached rows1226 rows2275 (by decide +kernel)

theorem refl1227 : ∀ r ∈ rows1227, ∃ q ∈ rows2274, MirrorRow r q :=
  reflectRow_reached rows1227 rows2274 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1207 : RangePair 1207 1208 :=
  onePair 1207 (pair_covered ret_all_complete scope ranks1207 linked (by decide +kernel) 1207 22 (by decide)
    rows1207 rows2294 actual1207 actual2294 refl1207 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1207))

private theorem pair1208 : RangePair 1208 1209 :=
  onePair 1208 (pair_covered ret_all_complete scope ranks1208 linked (by decide +kernel) 1208 22 (by decide)
    rows1208 rows2293 actual1208 actual2293 refl1208 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1208))

private theorem pair1209 : RangePair 1209 1210 :=
  onePair 1209 (pair_covered ret_all_complete scope ranks1209 linked (by decide +kernel) 1209 22 (by decide)
    rows1209 rows2292 actual1209 actual2292 refl1209 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1209))

private theorem pair1210 : RangePair 1210 1211 :=
  onePair 1210 (pair_covered ret_all_complete scope ranks1210 linked (by decide +kernel) 1210 22 (by decide)
    rows1210 rows2291 actual1210 actual2291 refl1210 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1210))

private theorem pair1211 : RangePair 1211 1212 :=
  onePair 1211 (pair_covered ret_all_complete scope ranks1211 linked (by decide +kernel) 1211 22 (by decide)
    rows1211 rows2290 actual1211 actual2290 refl1211 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1211))

private theorem pair1212 : RangePair 1212 1213 :=
  onePair 1212 (pair_covered ret_all_complete scope ranks1212 linked (by decide +kernel) 1212 22 (by decide)
    rows1212 rows2289 actual1212 actual2289 refl1212 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1212))

private theorem pair1213 : RangePair 1213 1214 :=
  onePair 1213 (pair_covered ret_all_complete scope ranks1213 linked (by decide +kernel) 1213 22 (by decide)
    rows1213 rows2288 actual1213 actual2288 refl1213 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1213))

private theorem pair1214 : RangePair 1214 1215 :=
  onePair 1214 (pair_covered ret_all_complete scope ranks1214 linked (by decide +kernel) 1214 22 (by decide)
    rows1214 rows2287 actual1214 actual2287 refl1214 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1214))

private theorem pair1215 : RangePair 1215 1216 :=
  onePair 1215 (pair_covered ret_all_complete scope ranks1215 linked (by decide +kernel) 1215 22 (by decide)
    rows1215 rows2286 actual1215 actual2286 refl1215 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1215))

private theorem pair1216 : RangePair 1216 1217 :=
  onePair 1216 (pair_covered ret_all_complete scope ranks1216 linked (by decide +kernel) 1216 22 (by decide)
    rows1216 rows2285 actual1216 actual2285 refl1216 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1216))

private theorem pair1217 : RangePair 1217 1218 :=
  onePair 1217 (pair_covered ret_all_complete scope ranks1217 linked (by decide +kernel) 1217 22 (by decide)
    rows1217 rows2284 actual1217 actual2284 refl1217 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1217))

private theorem pair1218 : RangePair 1218 1219 :=
  onePair 1218 (pair_covered ret_all_complete scope ranks1218 linked (by decide +kernel) 1218 22 (by decide)
    rows1218 rows2283 actual1218 actual2283 refl1218 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1218))

private theorem pair1219 : RangePair 1219 1220 :=
  onePair 1219 (pair_covered ret_all_complete scope ranks1219 linked (by decide +kernel) 1219 22 (by decide)
    rows1219 rows2282 actual1219 actual2282 refl1219 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1219))

private theorem pair1220 : RangePair 1220 1221 :=
  onePair 1220 (pair_covered ret_all_complete scope ranks1220 linked (by decide +kernel) 1220 22 (by decide)
    rows1220 rows2281 actual1220 actual2281 refl1220 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1220))

private theorem pair1221 : RangePair 1221 1222 :=
  onePair 1221 (pair_covered ret_all_complete scope ranks1221 linked (by decide +kernel) 1221 22 (by decide)
    rows1221 rows2280 actual1221 actual2280 refl1221 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1221))

private theorem pair1222 : RangePair 1222 1223 :=
  onePair 1222 (pair_covered ret_all_complete scope ranks1222 linked (by decide +kernel) 1222 22 (by decide)
    rows1222 rows2279 actual1222 actual2279 refl1222 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1222))

private theorem pair1223 : RangePair 1223 1224 :=
  onePair 1223 (pair_covered ret_all_complete scope ranks1223 linked (by decide +kernel) 1223 22 (by decide)
    rows1223 rows2278 actual1223 actual2278 refl1223 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1223))

private theorem pair1224 : RangePair 1224 1225 :=
  onePair 1224 (pair_covered ret_all_complete scope ranks1224 linked (by decide +kernel) 1224 22 (by decide)
    rows1224 rows2277 actual1224 actual2277 refl1224 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1224))

private theorem pair1225 : RangePair 1225 1226 :=
  onePair 1225 (pair_covered ret_all_complete scope ranks1225 linked (by decide +kernel) 1225 22 (by decide)
    rows1225 rows2276 actual1225 actual2276 refl1225 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1225))

private theorem pair1226 : RangePair 1226 1227 :=
  onePair 1226 (pair_covered ret_all_complete scope ranks1226 linked (by decide +kernel) 1226 22 (by decide)
    rows1226 rows2275 actual1226 actual2275 refl1226 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1226))

private theorem pair1227 : RangePair 1227 1228 :=
  onePair 1227 (pair_covered ret_all_complete scope ranks1227 linked (by decide +kernel) 1227 22 (by decide)
    rows1227 rows2274 actual1227 actual2274 refl1227 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1227))

theorem complete : RangePair 1207 1228 := 
  (joinPair (joinPair (joinPair (joinPair pair1207 pair1208) (joinPair pair1209 (joinPair pair1210 pair1211))) (joinPair (joinPair pair1212 pair1213) (joinPair pair1214 (joinPair pair1215 pair1216)))) (joinPair (joinPair (joinPair pair1217 pair1218) (joinPair pair1219 (joinPair pair1220 pair1221))) (joinPair (joinPair pair1222 (joinPair pair1223 pair1224)) (joinPair pair1225 (joinPair pair1226 pair1227)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1207_1228
