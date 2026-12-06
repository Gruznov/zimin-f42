import Zimin.F42.BlockCatalogue.UpperBlocks.B1249_1270.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1249_1270
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk20608 {r : LabelGraph.Row} (h : r ∈ r020608) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk20736 {r : LabelGraph.Row} (h : r ∈ r020736) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk20864 {r : LabelGraph.Row} (h : r ∈ r020864) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk20992 {r : LabelGraph.Row} (h : r ∈ r020992) : r ∈ blockRows := by
  have hs : r ∈ seg020480 := by
    simp only [seg020480, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))

private theorem chunk34816 {r : LabelGraph.Row} (h : r ∈ r034816) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk34944 {r : LabelGraph.Row} (h : r ∈ r034944) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35072 {r : LabelGraph.Row} (h : r ∈ r035072) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1249 : rows1249 = (r020608.drop 86).take 18 := by decide +kernel
theorem actual1249 (r : LabelGraph.Row) (hr : r ∈ rows1249) : r ∈ blockRows := by
  rw [src1249] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src1250 : rows1250 = (r020608.drop 104).take 15 := by decide +kernel
theorem actual1250 (r : LabelGraph.Row) (hr : r ∈ rows1250) : r ∈ blockRows := by
  rw [src1250] at hr
  exact chunk20608 (mem_slice rfl hr)

private theorem src1251 : rows1251 = (r020608.drop 119).take 9 ++ (r020736.drop 0).take 3 := by decide +kernel
theorem actual1251 (r : LabelGraph.Row) (hr : r ∈ rows1251) : r ∈ blockRows := by
  rw [src1251] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20608 (mem_slice rfl h)) (fun h => chunk20736 (mem_slice rfl h))

private theorem src1252 : rows1252 = (r020736.drop 3).take 18 := by decide +kernel
theorem actual1252 (r : LabelGraph.Row) (hr : r ∈ rows1252) : r ∈ blockRows := by
  rw [src1252] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1253 : rows1253 = (r020736.drop 21).take 15 := by decide +kernel
theorem actual1253 (r : LabelGraph.Row) (hr : r ∈ rows1253) : r ∈ blockRows := by
  rw [src1253] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1254 : rows1254 = (r020736.drop 36).take 11 := by decide +kernel
theorem actual1254 (r : LabelGraph.Row) (hr : r ∈ rows1254) : r ∈ blockRows := by
  rw [src1254] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1255 : rows1255 = (r020736.drop 47).take 15 := by decide +kernel
theorem actual1255 (r : LabelGraph.Row) (hr : r ∈ rows1255) : r ∈ blockRows := by
  rw [src1255] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1256 : rows1256 = (r020736.drop 62).take 15 := by decide +kernel
theorem actual1256 (r : LabelGraph.Row) (hr : r ∈ rows1256) : r ∈ blockRows := by
  rw [src1256] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1257 : rows1257 = (r020736.drop 77).take 11 := by decide +kernel
theorem actual1257 (r : LabelGraph.Row) (hr : r ∈ rows1257) : r ∈ blockRows := by
  rw [src1257] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1258 : rows1258 = (r020736.drop 88).take 12 := by decide +kernel
theorem actual1258 (r : LabelGraph.Row) (hr : r ∈ rows1258) : r ∈ blockRows := by
  rw [src1258] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1259 : rows1259 = (r020736.drop 100).take 18 := by decide +kernel
theorem actual1259 (r : LabelGraph.Row) (hr : r ∈ rows1259) : r ∈ blockRows := by
  rw [src1259] at hr
  exact chunk20736 (mem_slice rfl hr)

private theorem src1260 : rows1260 = (r020736.drop 118).take 10 ++ (r020864.drop 0).take 5 := by decide +kernel
theorem actual1260 (r : LabelGraph.Row) (hr : r ∈ rows1260) : r ∈ blockRows := by
  rw [src1260] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20736 (mem_slice rfl h)) (fun h => chunk20864 (mem_slice rfl h))

private theorem src1261 : rows1261 = (r020864.drop 5).take 12 := by decide +kernel
theorem actual1261 (r : LabelGraph.Row) (hr : r ∈ rows1261) : r ∈ blockRows := by
  rw [src1261] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1262 : rows1262 = (r020864.drop 17).take 18 := by decide +kernel
theorem actual1262 (r : LabelGraph.Row) (hr : r ∈ rows1262) : r ∈ blockRows := by
  rw [src1262] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1263 : rows1263 = (r020864.drop 35).take 15 := by decide +kernel
theorem actual1263 (r : LabelGraph.Row) (hr : r ∈ rows1263) : r ∈ blockRows := by
  rw [src1263] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1264 : rows1264 = (r020864.drop 50).take 11 := by decide +kernel
theorem actual1264 (r : LabelGraph.Row) (hr : r ∈ rows1264) : r ∈ blockRows := by
  rw [src1264] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1265 : rows1265 = (r020864.drop 61).take 15 := by decide +kernel
theorem actual1265 (r : LabelGraph.Row) (hr : r ∈ rows1265) : r ∈ blockRows := by
  rw [src1265] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1266 : rows1266 = (r020864.drop 76).take 15 := by decide +kernel
theorem actual1266 (r : LabelGraph.Row) (hr : r ∈ rows1266) : r ∈ blockRows := by
  rw [src1266] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1267 : rows1267 = (r020864.drop 91).take 11 := by decide +kernel
theorem actual1267 (r : LabelGraph.Row) (hr : r ∈ rows1267) : r ∈ blockRows := by
  rw [src1267] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1268 : rows1268 = (r020864.drop 102).take 12 := by decide +kernel
theorem actual1268 (r : LabelGraph.Row) (hr : r ∈ rows1268) : r ∈ blockRows := by
  rw [src1268] at hr
  exact chunk20864 (mem_slice rfl hr)

private theorem src1269 : rows1269 = (r020864.drop 114).take 14 ++ (r020992.drop 0).take 4 := by decide +kernel
theorem actual1269 (r : LabelGraph.Row) (hr : r ∈ rows1269) : r ∈ blockRows := by
  rw [src1269] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk20864 (mem_slice rfl h)) (fun h => chunk20992 (mem_slice rfl h))

private theorem src2232 : rows2232 = (r034816.drop 2).take 18 := by decide +kernel
theorem actual2232 (r : LabelGraph.Row) (hr : r ∈ rows2232) : r ∈ blockRows := by
  rw [src2232] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2233 : rows2233 = (r034816.drop 20).take 12 := by decide +kernel
theorem actual2233 (r : LabelGraph.Row) (hr : r ∈ rows2233) : r ∈ blockRows := by
  rw [src2233] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2234 : rows2234 = (r034816.drop 32).take 11 := by decide +kernel
theorem actual2234 (r : LabelGraph.Row) (hr : r ∈ rows2234) : r ∈ blockRows := by
  rw [src2234] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2235 : rows2235 = (r034816.drop 43).take 15 := by decide +kernel
theorem actual2235 (r : LabelGraph.Row) (hr : r ∈ rows2235) : r ∈ blockRows := by
  rw [src2235] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2236 : rows2236 = (r034816.drop 58).take 15 := by decide +kernel
theorem actual2236 (r : LabelGraph.Row) (hr : r ∈ rows2236) : r ∈ blockRows := by
  rw [src2236] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2237 : rows2237 = (r034816.drop 73).take 11 := by decide +kernel
theorem actual2237 (r : LabelGraph.Row) (hr : r ∈ rows2237) : r ∈ blockRows := by
  rw [src2237] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2238 : rows2238 = (r034816.drop 84).take 15 := by decide +kernel
theorem actual2238 (r : LabelGraph.Row) (hr : r ∈ rows2238) : r ∈ blockRows := by
  rw [src2238] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2239 : rows2239 = (r034816.drop 99).take 18 := by decide +kernel
theorem actual2239 (r : LabelGraph.Row) (hr : r ∈ rows2239) : r ∈ blockRows := by
  rw [src2239] at hr
  exact chunk34816 (mem_slice rfl hr)

private theorem src2240 : rows2240 = (r034816.drop 117).take 11 ++ (r034944.drop 0).take 1 := by decide +kernel
theorem actual2240 (r : LabelGraph.Row) (hr : r ∈ rows2240) : r ∈ blockRows := by
  rw [src2240] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk34816 (mem_slice rfl h)) (fun h => chunk34944 (mem_slice rfl h))

private theorem src2241 : rows2241 = (r034944.drop 1).take 15 := by decide +kernel
theorem actual2241 (r : LabelGraph.Row) (hr : r ∈ rows2241) : r ∈ blockRows := by
  rw [src2241] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2242 : rows2242 = (r034944.drop 16).take 18 := by decide +kernel
theorem actual2242 (r : LabelGraph.Row) (hr : r ∈ rows2242) : r ∈ blockRows := by
  rw [src2242] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2243 : rows2243 = (r034944.drop 34).take 12 := by decide +kernel
theorem actual2243 (r : LabelGraph.Row) (hr : r ∈ rows2243) : r ∈ blockRows := by
  rw [src2243] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2244 : rows2244 = (r034944.drop 46).take 11 := by decide +kernel
theorem actual2244 (r : LabelGraph.Row) (hr : r ∈ rows2244) : r ∈ blockRows := by
  rw [src2244] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2245 : rows2245 = (r034944.drop 57).take 15 := by decide +kernel
theorem actual2245 (r : LabelGraph.Row) (hr : r ∈ rows2245) : r ∈ blockRows := by
  rw [src2245] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2246 : rows2246 = (r034944.drop 72).take 15 := by decide +kernel
theorem actual2246 (r : LabelGraph.Row) (hr : r ∈ rows2246) : r ∈ blockRows := by
  rw [src2246] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2247 : rows2247 = (r034944.drop 87).take 11 := by decide +kernel
theorem actual2247 (r : LabelGraph.Row) (hr : r ∈ rows2247) : r ∈ blockRows := by
  rw [src2247] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2248 : rows2248 = (r034944.drop 98).take 15 := by decide +kernel
theorem actual2248 (r : LabelGraph.Row) (hr : r ∈ rows2248) : r ∈ blockRows := by
  rw [src2248] at hr
  exact chunk34944 (mem_slice rfl hr)

private theorem src2249 : rows2249 = (r034944.drop 113).take 15 ++ (r035072.drop 0).take 3 := by decide +kernel
theorem actual2249 (r : LabelGraph.Row) (hr : r ∈ rows2249) : r ∈ blockRows := by
  rw [src2249] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk34944 (mem_slice rfl h)) (fun h => chunk35072 (mem_slice rfl h))

private theorem src2250 : rows2250 = (r035072.drop 3).take 12 := by decide +kernel
theorem actual2250 (r : LabelGraph.Row) (hr : r ∈ rows2250) : r ∈ blockRows := by
  rw [src2250] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2251 : rows2251 = (r035072.drop 15).take 15 := by decide +kernel
theorem actual2251 (r : LabelGraph.Row) (hr : r ∈ rows2251) : r ∈ blockRows := by
  rw [src2251] at hr
  exact chunk35072 (mem_slice rfl hr)

private theorem src2252 : rows2252 = (r035072.drop 30).take 18 := by decide +kernel
theorem actual2252 (r : LabelGraph.Row) (hr : r ∈ rows2252) : r ∈ blockRows := by
  rw [src2252] at hr
  exact chunk35072 (mem_slice rfl hr)

theorem refl1249 : ∀ r ∈ rows1249, ∃ q ∈ rows2252, MirrorRow r q :=
  reflectRow_reached rows1249 rows2252 (by decide +kernel)

theorem refl1250 : ∀ r ∈ rows1250, ∃ q ∈ rows2251, MirrorRow r q :=
  reflectRow_reached rows1250 rows2251 (by decide +kernel)

theorem refl1251 : ∀ r ∈ rows1251, ∃ q ∈ rows2250, MirrorRow r q :=
  reflectRow_reached rows1251 rows2250 (by decide +kernel)

theorem refl1252 : ∀ r ∈ rows1252, ∃ q ∈ rows2249, MirrorRow r q :=
  reflectRow_reached rows1252 rows2249 (by decide +kernel)

theorem refl1253 : ∀ r ∈ rows1253, ∃ q ∈ rows2248, MirrorRow r q :=
  reflectRow_reached rows1253 rows2248 (by decide +kernel)

theorem refl1254 : ∀ r ∈ rows1254, ∃ q ∈ rows2247, MirrorRow r q :=
  reflectRow_reached rows1254 rows2247 (by decide +kernel)

theorem refl1255 : ∀ r ∈ rows1255, ∃ q ∈ rows2246, MirrorRow r q :=
  reflectRow_reached rows1255 rows2246 (by decide +kernel)

theorem refl1256 : ∀ r ∈ rows1256, ∃ q ∈ rows2245, MirrorRow r q :=
  reflectRow_reached rows1256 rows2245 (by decide +kernel)

theorem refl1257 : ∀ r ∈ rows1257, ∃ q ∈ rows2244, MirrorRow r q :=
  reflectRow_reached rows1257 rows2244 (by decide +kernel)

theorem refl1258 : ∀ r ∈ rows1258, ∃ q ∈ rows2243, MirrorRow r q :=
  reflectRow_reached rows1258 rows2243 (by decide +kernel)

theorem refl1259 : ∀ r ∈ rows1259, ∃ q ∈ rows2242, MirrorRow r q :=
  reflectRow_reached rows1259 rows2242 (by decide +kernel)

theorem refl1260 : ∀ r ∈ rows1260, ∃ q ∈ rows2241, MirrorRow r q :=
  reflectRow_reached rows1260 rows2241 (by decide +kernel)

theorem refl1261 : ∀ r ∈ rows1261, ∃ q ∈ rows2240, MirrorRow r q :=
  reflectRow_reached rows1261 rows2240 (by decide +kernel)

theorem refl1262 : ∀ r ∈ rows1262, ∃ q ∈ rows2239, MirrorRow r q :=
  reflectRow_reached rows1262 rows2239 (by decide +kernel)

theorem refl1263 : ∀ r ∈ rows1263, ∃ q ∈ rows2238, MirrorRow r q :=
  reflectRow_reached rows1263 rows2238 (by decide +kernel)

theorem refl1264 : ∀ r ∈ rows1264, ∃ q ∈ rows2237, MirrorRow r q :=
  reflectRow_reached rows1264 rows2237 (by decide +kernel)

theorem refl1265 : ∀ r ∈ rows1265, ∃ q ∈ rows2236, MirrorRow r q :=
  reflectRow_reached rows1265 rows2236 (by decide +kernel)

theorem refl1266 : ∀ r ∈ rows1266, ∃ q ∈ rows2235, MirrorRow r q :=
  reflectRow_reached rows1266 rows2235 (by decide +kernel)

theorem refl1267 : ∀ r ∈ rows1267, ∃ q ∈ rows2234, MirrorRow r q :=
  reflectRow_reached rows1267 rows2234 (by decide +kernel)

theorem refl1268 : ∀ r ∈ rows1268, ∃ q ∈ rows2233, MirrorRow r q :=
  reflectRow_reached rows1268 rows2233 (by decide +kernel)

theorem refl1269 : ∀ r ∈ rows1269, ∃ q ∈ rows2232, MirrorRow r q :=
  reflectRow_reached rows1269 rows2232 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1249 : RangePair 1249 1250 :=
  onePair 1249 (pair_covered ret_all_complete scope ranks1249 linked (by decide +kernel) 1249 22 (by decide)
    rows1249 rows2252 actual1249 actual2252 refl1249 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1249))

private theorem pair1250 : RangePair 1250 1251 :=
  onePair 1250 (pair_covered ret_all_complete scope ranks1250 linked (by decide +kernel) 1250 22 (by decide)
    rows1250 rows2251 actual1250 actual2251 refl1250 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1250))

private theorem pair1251 : RangePair 1251 1252 :=
  onePair 1251 (pair_covered ret_all_complete scope ranks1251 linked (by decide +kernel) 1251 22 (by decide)
    rows1251 rows2250 actual1251 actual2250 refl1251 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1251))

private theorem pair1252 : RangePair 1252 1253 :=
  onePair 1252 (pair_covered ret_all_complete scope ranks1252 linked (by decide +kernel) 1252 22 (by decide)
    rows1252 rows2249 actual1252 actual2249 refl1252 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1252))

private theorem pair1253 : RangePair 1253 1254 :=
  onePair 1253 (pair_covered ret_all_complete scope ranks1253 linked (by decide +kernel) 1253 22 (by decide)
    rows1253 rows2248 actual1253 actual2248 refl1253 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1253))

private theorem pair1254 : RangePair 1254 1255 :=
  onePair 1254 (pair_covered ret_all_complete scope ranks1254 linked (by decide +kernel) 1254 22 (by decide)
    rows1254 rows2247 actual1254 actual2247 refl1254 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1254))

private theorem pair1255 : RangePair 1255 1256 :=
  onePair 1255 (pair_covered ret_all_complete scope ranks1255 linked (by decide +kernel) 1255 22 (by decide)
    rows1255 rows2246 actual1255 actual2246 refl1255 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1255))

private theorem pair1256 : RangePair 1256 1257 :=
  onePair 1256 (pair_covered ret_all_complete scope ranks1256 linked (by decide +kernel) 1256 22 (by decide)
    rows1256 rows2245 actual1256 actual2245 refl1256 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1256))

private theorem pair1257 : RangePair 1257 1258 :=
  onePair 1257 (pair_covered ret_all_complete scope ranks1257 linked (by decide +kernel) 1257 22 (by decide)
    rows1257 rows2244 actual1257 actual2244 refl1257 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1257))

private theorem pair1258 : RangePair 1258 1259 :=
  onePair 1258 (pair_covered ret_all_complete scope ranks1258 linked (by decide +kernel) 1258 22 (by decide)
    rows1258 rows2243 actual1258 actual2243 refl1258 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1258))

private theorem pair1259 : RangePair 1259 1260 :=
  onePair 1259 (pair_covered ret_all_complete scope ranks1259 linked (by decide +kernel) 1259 22 (by decide)
    rows1259 rows2242 actual1259 actual2242 refl1259 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1259))

private theorem pair1260 : RangePair 1260 1261 :=
  onePair 1260 (pair_covered ret_all_complete scope ranks1260 linked (by decide +kernel) 1260 22 (by decide)
    rows1260 rows2241 actual1260 actual2241 refl1260 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1260))

private theorem pair1261 : RangePair 1261 1262 :=
  onePair 1261 (pair_covered ret_all_complete scope ranks1261 linked (by decide +kernel) 1261 22 (by decide)
    rows1261 rows2240 actual1261 actual2240 refl1261 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1261))

private theorem pair1262 : RangePair 1262 1263 :=
  onePair 1262 (pair_covered ret_all_complete scope ranks1262 linked (by decide +kernel) 1262 22 (by decide)
    rows1262 rows2239 actual1262 actual2239 refl1262 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1262))

private theorem pair1263 : RangePair 1263 1264 :=
  onePair 1263 (pair_covered ret_all_complete scope ranks1263 linked (by decide +kernel) 1263 22 (by decide)
    rows1263 rows2238 actual1263 actual2238 refl1263 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1263))

private theorem pair1264 : RangePair 1264 1265 :=
  onePair 1264 (pair_covered ret_all_complete scope ranks1264 linked (by decide +kernel) 1264 22 (by decide)
    rows1264 rows2237 actual1264 actual2237 refl1264 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1264))

private theorem pair1265 : RangePair 1265 1266 :=
  onePair 1265 (pair_covered ret_all_complete scope ranks1265 linked (by decide +kernel) 1265 22 (by decide)
    rows1265 rows2236 actual1265 actual2236 refl1265 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1265))

private theorem pair1266 : RangePair 1266 1267 :=
  onePair 1266 (pair_covered ret_all_complete scope ranks1266 linked (by decide +kernel) 1266 22 (by decide)
    rows1266 rows2235 actual1266 actual2235 refl1266 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1266))

private theorem pair1267 : RangePair 1267 1268 :=
  onePair 1267 (pair_covered ret_all_complete scope ranks1267 linked (by decide +kernel) 1267 22 (by decide)
    rows1267 rows2234 actual1267 actual2234 refl1267 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1267))

private theorem pair1268 : RangePair 1268 1269 :=
  onePair 1268 (pair_covered ret_all_complete scope ranks1268 linked (by decide +kernel) 1268 22 (by decide)
    rows1268 rows2233 actual1268 actual2233 refl1268 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1268))

private theorem pair1269 : RangePair 1269 1270 :=
  onePair 1269 (pair_covered ret_all_complete scope ranks1269 linked (by decide +kernel) 1269 22 (by decide)
    rows1269 rows2232 actual1269 actual2232 refl1269 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1269))

theorem complete : RangePair 1249 1270 := 
  (joinPair (joinPair (joinPair (joinPair pair1249 pair1250) (joinPair pair1251 (joinPair pair1252 pair1253))) (joinPair (joinPair pair1254 pair1255) (joinPair pair1256 (joinPair pair1257 pair1258)))) (joinPair (joinPair (joinPair pair1259 pair1260) (joinPair pair1261 (joinPair pair1262 pair1263))) (joinPair (joinPair pair1264 (joinPair pair1265 pair1266)) (joinPair pair1267 (joinPair pair1268 pair1269)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1249_1270
