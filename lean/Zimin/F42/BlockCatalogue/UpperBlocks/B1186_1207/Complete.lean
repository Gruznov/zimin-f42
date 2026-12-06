import Zimin.F42.BlockCatalogue.UpperBlocks.B1186_1207.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1186_1207
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk19712 {r : LabelGraph.Row} (h : r ∈ r019712) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19840 {r : LabelGraph.Row} (h : r ∈ r019840) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19968 {r : LabelGraph.Row} (h : r ∈ r019968) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk20096 {r : LabelGraph.Row} (h : r ∈ r020096) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk35712 {r : LabelGraph.Row} (h : r ∈ r035712) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35840 {r : LabelGraph.Row} (h : r ∈ r035840) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk35968 {r : LabelGraph.Row} (h : r ∈ r035968) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1186 : rows1186 = (r019712.drop 87).take 18 := by decide +kernel
theorem actual1186 (r : LabelGraph.Row) (hr : r ∈ rows1186) : r ∈ blockRows := by
  rw [src1186] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src1187 : rows1187 = (r019712.drop 105).take 15 := by decide +kernel
theorem actual1187 (r : LabelGraph.Row) (hr : r ∈ rows1187) : r ∈ blockRows := by
  rw [src1187] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src1188 : rows1188 = (r019712.drop 120).take 8 ++ (r019840.drop 0).take 4 := by decide +kernel
theorem actual1188 (r : LabelGraph.Row) (hr : r ∈ rows1188) : r ∈ blockRows := by
  rw [src1188] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19712 (mem_slice rfl h)) (fun h => chunk19840 (mem_slice rfl h))

private theorem src1189 : rows1189 = (r019840.drop 4).take 18 := by decide +kernel
theorem actual1189 (r : LabelGraph.Row) (hr : r ∈ rows1189) : r ∈ blockRows := by
  rw [src1189] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1190 : rows1190 = (r019840.drop 22).take 15 := by decide +kernel
theorem actual1190 (r : LabelGraph.Row) (hr : r ∈ rows1190) : r ∈ blockRows := by
  rw [src1190] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1191 : rows1191 = (r019840.drop 37).take 11 := by decide +kernel
theorem actual1191 (r : LabelGraph.Row) (hr : r ∈ rows1191) : r ∈ blockRows := by
  rw [src1191] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1192 : rows1192 = (r019840.drop 48).take 15 := by decide +kernel
theorem actual1192 (r : LabelGraph.Row) (hr : r ∈ rows1192) : r ∈ blockRows := by
  rw [src1192] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1193 : rows1193 = (r019840.drop 63).take 15 := by decide +kernel
theorem actual1193 (r : LabelGraph.Row) (hr : r ∈ rows1193) : r ∈ blockRows := by
  rw [src1193] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1194 : rows1194 = (r019840.drop 78).take 11 := by decide +kernel
theorem actual1194 (r : LabelGraph.Row) (hr : r ∈ rows1194) : r ∈ blockRows := by
  rw [src1194] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1195 : rows1195 = (r019840.drop 89).take 12 := by decide +kernel
theorem actual1195 (r : LabelGraph.Row) (hr : r ∈ rows1195) : r ∈ blockRows := by
  rw [src1195] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1196 : rows1196 = (r019840.drop 101).take 18 := by decide +kernel
theorem actual1196 (r : LabelGraph.Row) (hr : r ∈ rows1196) : r ∈ blockRows := by
  rw [src1196] at hr
  exact chunk19840 (mem_slice rfl hr)

private theorem src1197 : rows1197 = (r019840.drop 119).take 9 ++ (r019968.drop 0).take 6 := by decide +kernel
theorem actual1197 (r : LabelGraph.Row) (hr : r ∈ rows1197) : r ∈ blockRows := by
  rw [src1197] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19840 (mem_slice rfl h)) (fun h => chunk19968 (mem_slice rfl h))

private theorem src1198 : rows1198 = (r019968.drop 6).take 12 := by decide +kernel
theorem actual1198 (r : LabelGraph.Row) (hr : r ∈ rows1198) : r ∈ blockRows := by
  rw [src1198] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1199 : rows1199 = (r019968.drop 18).take 18 := by decide +kernel
theorem actual1199 (r : LabelGraph.Row) (hr : r ∈ rows1199) : r ∈ blockRows := by
  rw [src1199] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1200 : rows1200 = (r019968.drop 36).take 15 := by decide +kernel
theorem actual1200 (r : LabelGraph.Row) (hr : r ∈ rows1200) : r ∈ blockRows := by
  rw [src1200] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1201 : rows1201 = (r019968.drop 51).take 11 := by decide +kernel
theorem actual1201 (r : LabelGraph.Row) (hr : r ∈ rows1201) : r ∈ blockRows := by
  rw [src1201] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1202 : rows1202 = (r019968.drop 62).take 15 := by decide +kernel
theorem actual1202 (r : LabelGraph.Row) (hr : r ∈ rows1202) : r ∈ blockRows := by
  rw [src1202] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1203 : rows1203 = (r019968.drop 77).take 15 := by decide +kernel
theorem actual1203 (r : LabelGraph.Row) (hr : r ∈ rows1203) : r ∈ blockRows := by
  rw [src1203] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1204 : rows1204 = (r019968.drop 92).take 11 := by decide +kernel
theorem actual1204 (r : LabelGraph.Row) (hr : r ∈ rows1204) : r ∈ blockRows := by
  rw [src1204] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1205 : rows1205 = (r019968.drop 103).take 12 := by decide +kernel
theorem actual1205 (r : LabelGraph.Row) (hr : r ∈ rows1205) : r ∈ blockRows := by
  rw [src1205] at hr
  exact chunk19968 (mem_slice rfl hr)

private theorem src1206 : rows1206 = (r019968.drop 115).take 13 ++ (r020096.drop 0).take 5 := by decide +kernel
theorem actual1206 (r : LabelGraph.Row) (hr : r ∈ rows1206) : r ∈ blockRows := by
  rw [src1206] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19968 (mem_slice rfl h)) (fun h => chunk20096 (mem_slice rfl h))

private theorem src2295 : rows2295 = (r035712.drop 1).take 18 := by decide +kernel
theorem actual2295 (r : LabelGraph.Row) (hr : r ∈ rows2295) : r ∈ blockRows := by
  rw [src2295] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2296 : rows2296 = (r035712.drop 19).take 12 := by decide +kernel
theorem actual2296 (r : LabelGraph.Row) (hr : r ∈ rows2296) : r ∈ blockRows := by
  rw [src2296] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2297 : rows2297 = (r035712.drop 31).take 11 := by decide +kernel
theorem actual2297 (r : LabelGraph.Row) (hr : r ∈ rows2297) : r ∈ blockRows := by
  rw [src2297] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2298 : rows2298 = (r035712.drop 42).take 15 := by decide +kernel
theorem actual2298 (r : LabelGraph.Row) (hr : r ∈ rows2298) : r ∈ blockRows := by
  rw [src2298] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2299 : rows2299 = (r035712.drop 57).take 15 := by decide +kernel
theorem actual2299 (r : LabelGraph.Row) (hr : r ∈ rows2299) : r ∈ blockRows := by
  rw [src2299] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2300 : rows2300 = (r035712.drop 72).take 11 := by decide +kernel
theorem actual2300 (r : LabelGraph.Row) (hr : r ∈ rows2300) : r ∈ blockRows := by
  rw [src2300] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2301 : rows2301 = (r035712.drop 83).take 15 := by decide +kernel
theorem actual2301 (r : LabelGraph.Row) (hr : r ∈ rows2301) : r ∈ blockRows := by
  rw [src2301] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2302 : rows2302 = (r035712.drop 98).take 18 := by decide +kernel
theorem actual2302 (r : LabelGraph.Row) (hr : r ∈ rows2302) : r ∈ blockRows := by
  rw [src2302] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2303 : rows2303 = (r035712.drop 116).take 12 := by decide +kernel
theorem actual2303 (r : LabelGraph.Row) (hr : r ∈ rows2303) : r ∈ blockRows := by
  rw [src2303] at hr
  exact chunk35712 (mem_slice rfl hr)

private theorem src2304 : rows2304 = (r035840.drop 0).take 15 := by decide +kernel
theorem actual2304 (r : LabelGraph.Row) (hr : r ∈ rows2304) : r ∈ blockRows := by
  rw [src2304] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2305 : rows2305 = (r035840.drop 15).take 18 := by decide +kernel
theorem actual2305 (r : LabelGraph.Row) (hr : r ∈ rows2305) : r ∈ blockRows := by
  rw [src2305] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2306 : rows2306 = (r035840.drop 33).take 12 := by decide +kernel
theorem actual2306 (r : LabelGraph.Row) (hr : r ∈ rows2306) : r ∈ blockRows := by
  rw [src2306] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2307 : rows2307 = (r035840.drop 45).take 11 := by decide +kernel
theorem actual2307 (r : LabelGraph.Row) (hr : r ∈ rows2307) : r ∈ blockRows := by
  rw [src2307] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2308 : rows2308 = (r035840.drop 56).take 15 := by decide +kernel
theorem actual2308 (r : LabelGraph.Row) (hr : r ∈ rows2308) : r ∈ blockRows := by
  rw [src2308] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2309 : rows2309 = (r035840.drop 71).take 15 := by decide +kernel
theorem actual2309 (r : LabelGraph.Row) (hr : r ∈ rows2309) : r ∈ blockRows := by
  rw [src2309] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2310 : rows2310 = (r035840.drop 86).take 11 := by decide +kernel
theorem actual2310 (r : LabelGraph.Row) (hr : r ∈ rows2310) : r ∈ blockRows := by
  rw [src2310] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2311 : rows2311 = (r035840.drop 97).take 15 := by decide +kernel
theorem actual2311 (r : LabelGraph.Row) (hr : r ∈ rows2311) : r ∈ blockRows := by
  rw [src2311] at hr
  exact chunk35840 (mem_slice rfl hr)

private theorem src2312 : rows2312 = (r035840.drop 112).take 16 ++ (r035968.drop 0).take 2 := by decide +kernel
theorem actual2312 (r : LabelGraph.Row) (hr : r ∈ rows2312) : r ∈ blockRows := by
  rw [src2312] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk35840 (mem_slice rfl h)) (fun h => chunk35968 (mem_slice rfl h))

private theorem src2313 : rows2313 = (r035968.drop 2).take 12 := by decide +kernel
theorem actual2313 (r : LabelGraph.Row) (hr : r ∈ rows2313) : r ∈ blockRows := by
  rw [src2313] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2314 : rows2314 = (r035968.drop 14).take 15 := by decide +kernel
theorem actual2314 (r : LabelGraph.Row) (hr : r ∈ rows2314) : r ∈ blockRows := by
  rw [src2314] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2315 : rows2315 = (r035968.drop 29).take 18 := by decide +kernel
theorem actual2315 (r : LabelGraph.Row) (hr : r ∈ rows2315) : r ∈ blockRows := by
  rw [src2315] at hr
  exact chunk35968 (mem_slice rfl hr)

theorem refl1186 : ∀ r ∈ rows1186, ∃ q ∈ rows2315, MirrorRow r q :=
  reflectRow_reached rows1186 rows2315 (by decide +kernel)

theorem refl1187 : ∀ r ∈ rows1187, ∃ q ∈ rows2314, MirrorRow r q :=
  reflectRow_reached rows1187 rows2314 (by decide +kernel)

theorem refl1188 : ∀ r ∈ rows1188, ∃ q ∈ rows2313, MirrorRow r q :=
  reflectRow_reached rows1188 rows2313 (by decide +kernel)

theorem refl1189 : ∀ r ∈ rows1189, ∃ q ∈ rows2312, MirrorRow r q :=
  reflectRow_reached rows1189 rows2312 (by decide +kernel)

theorem refl1190 : ∀ r ∈ rows1190, ∃ q ∈ rows2311, MirrorRow r q :=
  reflectRow_reached rows1190 rows2311 (by decide +kernel)

theorem refl1191 : ∀ r ∈ rows1191, ∃ q ∈ rows2310, MirrorRow r q :=
  reflectRow_reached rows1191 rows2310 (by decide +kernel)

theorem refl1192 : ∀ r ∈ rows1192, ∃ q ∈ rows2309, MirrorRow r q :=
  reflectRow_reached rows1192 rows2309 (by decide +kernel)

theorem refl1193 : ∀ r ∈ rows1193, ∃ q ∈ rows2308, MirrorRow r q :=
  reflectRow_reached rows1193 rows2308 (by decide +kernel)

theorem refl1194 : ∀ r ∈ rows1194, ∃ q ∈ rows2307, MirrorRow r q :=
  reflectRow_reached rows1194 rows2307 (by decide +kernel)

theorem refl1195 : ∀ r ∈ rows1195, ∃ q ∈ rows2306, MirrorRow r q :=
  reflectRow_reached rows1195 rows2306 (by decide +kernel)

theorem refl1196 : ∀ r ∈ rows1196, ∃ q ∈ rows2305, MirrorRow r q :=
  reflectRow_reached rows1196 rows2305 (by decide +kernel)

theorem refl1197 : ∀ r ∈ rows1197, ∃ q ∈ rows2304, MirrorRow r q :=
  reflectRow_reached rows1197 rows2304 (by decide +kernel)

theorem refl1198 : ∀ r ∈ rows1198, ∃ q ∈ rows2303, MirrorRow r q :=
  reflectRow_reached rows1198 rows2303 (by decide +kernel)

theorem refl1199 : ∀ r ∈ rows1199, ∃ q ∈ rows2302, MirrorRow r q :=
  reflectRow_reached rows1199 rows2302 (by decide +kernel)

theorem refl1200 : ∀ r ∈ rows1200, ∃ q ∈ rows2301, MirrorRow r q :=
  reflectRow_reached rows1200 rows2301 (by decide +kernel)

theorem refl1201 : ∀ r ∈ rows1201, ∃ q ∈ rows2300, MirrorRow r q :=
  reflectRow_reached rows1201 rows2300 (by decide +kernel)

theorem refl1202 : ∀ r ∈ rows1202, ∃ q ∈ rows2299, MirrorRow r q :=
  reflectRow_reached rows1202 rows2299 (by decide +kernel)

theorem refl1203 : ∀ r ∈ rows1203, ∃ q ∈ rows2298, MirrorRow r q :=
  reflectRow_reached rows1203 rows2298 (by decide +kernel)

theorem refl1204 : ∀ r ∈ rows1204, ∃ q ∈ rows2297, MirrorRow r q :=
  reflectRow_reached rows1204 rows2297 (by decide +kernel)

theorem refl1205 : ∀ r ∈ rows1205, ∃ q ∈ rows2296, MirrorRow r q :=
  reflectRow_reached rows1205 rows2296 (by decide +kernel)

theorem refl1206 : ∀ r ∈ rows1206, ∃ q ∈ rows2295, MirrorRow r q :=
  reflectRow_reached rows1206 rows2295 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1186 : RangePair 1186 1187 :=
  onePair 1186 (pair_covered ret_all_complete scope ranks1186 linked (by decide +kernel) 1186 22 (by decide)
    rows1186 rows2315 actual1186 actual2315 refl1186 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1186))

private theorem pair1187 : RangePair 1187 1188 :=
  onePair 1187 (pair_covered ret_all_complete scope ranks1187 linked (by decide +kernel) 1187 22 (by decide)
    rows1187 rows2314 actual1187 actual2314 refl1187 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1187))

private theorem pair1188 : RangePair 1188 1189 :=
  onePair 1188 (pair_covered ret_all_complete scope ranks1188 linked (by decide +kernel) 1188 22 (by decide)
    rows1188 rows2313 actual1188 actual2313 refl1188 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1188))

private theorem pair1189 : RangePair 1189 1190 :=
  onePair 1189 (pair_covered ret_all_complete scope ranks1189 linked (by decide +kernel) 1189 22 (by decide)
    rows1189 rows2312 actual1189 actual2312 refl1189 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1189))

private theorem pair1190 : RangePair 1190 1191 :=
  onePair 1190 (pair_covered ret_all_complete scope ranks1190 linked (by decide +kernel) 1190 22 (by decide)
    rows1190 rows2311 actual1190 actual2311 refl1190 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1190))

private theorem pair1191 : RangePair 1191 1192 :=
  onePair 1191 (pair_covered ret_all_complete scope ranks1191 linked (by decide +kernel) 1191 22 (by decide)
    rows1191 rows2310 actual1191 actual2310 refl1191 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1191))

private theorem pair1192 : RangePair 1192 1193 :=
  onePair 1192 (pair_covered ret_all_complete scope ranks1192 linked (by decide +kernel) 1192 22 (by decide)
    rows1192 rows2309 actual1192 actual2309 refl1192 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1192))

private theorem pair1193 : RangePair 1193 1194 :=
  onePair 1193 (pair_covered ret_all_complete scope ranks1193 linked (by decide +kernel) 1193 22 (by decide)
    rows1193 rows2308 actual1193 actual2308 refl1193 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1193))

private theorem pair1194 : RangePair 1194 1195 :=
  onePair 1194 (pair_covered ret_all_complete scope ranks1194 linked (by decide +kernel) 1194 22 (by decide)
    rows1194 rows2307 actual1194 actual2307 refl1194 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1194))

private theorem pair1195 : RangePair 1195 1196 :=
  onePair 1195 (pair_covered ret_all_complete scope ranks1195 linked (by decide +kernel) 1195 22 (by decide)
    rows1195 rows2306 actual1195 actual2306 refl1195 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1195))

private theorem pair1196 : RangePair 1196 1197 :=
  onePair 1196 (pair_covered ret_all_complete scope ranks1196 linked (by decide +kernel) 1196 22 (by decide)
    rows1196 rows2305 actual1196 actual2305 refl1196 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1196))

private theorem pair1197 : RangePair 1197 1198 :=
  onePair 1197 (pair_covered ret_all_complete scope ranks1197 linked (by decide +kernel) 1197 22 (by decide)
    rows1197 rows2304 actual1197 actual2304 refl1197 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1197))

private theorem pair1198 : RangePair 1198 1199 :=
  onePair 1198 (pair_covered ret_all_complete scope ranks1198 linked (by decide +kernel) 1198 22 (by decide)
    rows1198 rows2303 actual1198 actual2303 refl1198 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1198))

private theorem pair1199 : RangePair 1199 1200 :=
  onePair 1199 (pair_covered ret_all_complete scope ranks1199 linked (by decide +kernel) 1199 22 (by decide)
    rows1199 rows2302 actual1199 actual2302 refl1199 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1199))

private theorem pair1200 : RangePair 1200 1201 :=
  onePair 1200 (pair_covered ret_all_complete scope ranks1200 linked (by decide +kernel) 1200 22 (by decide)
    rows1200 rows2301 actual1200 actual2301 refl1200 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1200))

private theorem pair1201 : RangePair 1201 1202 :=
  onePair 1201 (pair_covered ret_all_complete scope ranks1201 linked (by decide +kernel) 1201 22 (by decide)
    rows1201 rows2300 actual1201 actual2300 refl1201 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1201))

private theorem pair1202 : RangePair 1202 1203 :=
  onePair 1202 (pair_covered ret_all_complete scope ranks1202 linked (by decide +kernel) 1202 22 (by decide)
    rows1202 rows2299 actual1202 actual2299 refl1202 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1202))

private theorem pair1203 : RangePair 1203 1204 :=
  onePair 1203 (pair_covered ret_all_complete scope ranks1203 linked (by decide +kernel) 1203 22 (by decide)
    rows1203 rows2298 actual1203 actual2298 refl1203 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1203))

private theorem pair1204 : RangePair 1204 1205 :=
  onePair 1204 (pair_covered ret_all_complete scope ranks1204 linked (by decide +kernel) 1204 22 (by decide)
    rows1204 rows2297 actual1204 actual2297 refl1204 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1204))

private theorem pair1205 : RangePair 1205 1206 :=
  onePair 1205 (pair_covered ret_all_complete scope ranks1205 linked (by decide +kernel) 1205 22 (by decide)
    rows1205 rows2296 actual1205 actual2296 refl1205 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1205))

private theorem pair1206 : RangePair 1206 1207 :=
  onePair 1206 (pair_covered ret_all_complete scope ranks1206 linked (by decide +kernel) 1206 22 (by decide)
    rows1206 rows2295 actual1206 actual2295 refl1206 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1206))

theorem complete : RangePair 1186 1207 := 
  (joinPair (joinPair (joinPair (joinPair pair1186 pair1187) (joinPair pair1188 (joinPair pair1189 pair1190))) (joinPair (joinPair pair1191 pair1192) (joinPair pair1193 (joinPair pair1194 pair1195)))) (joinPair (joinPair (joinPair pair1196 pair1197) (joinPair pair1198 (joinPair pair1199 pair1200))) (joinPair (joinPair pair1201 (joinPair pair1202 pair1203)) (joinPair pair1204 (joinPair pair1205 pair1206)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1186_1207
