import Zimin.F42.BlockCatalogue.UpperBlocks.B1165_1186.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1165_1186
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk19456 {r : LabelGraph.Row} (h : r ∈ r019456) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19584 {r : LabelGraph.Row} (h : r ∈ r019584) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19712 {r : LabelGraph.Row} (h : r ∈ r019712) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk35968 {r : LabelGraph.Row} (h : r ∈ r035968) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk36096 {r : LabelGraph.Row} (h : r ∈ r036096) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk36224 {r : LabelGraph.Row} (h : r ∈ r036224) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem src1165 : rows1165 = (r019456.drop 49).take 15 := by decide +kernel
theorem actual1165 (r : LabelGraph.Row) (hr : r ∈ rows1165) : r ∈ blockRows := by
  rw [src1165] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src1166 : rows1166 = (r019456.drop 64).take 15 := by decide +kernel
theorem actual1166 (r : LabelGraph.Row) (hr : r ∈ rows1166) : r ∈ blockRows := by
  rw [src1166] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src1167 : rows1167 = (r019456.drop 79).take 17 := by decide +kernel
theorem actual1167 (r : LabelGraph.Row) (hr : r ∈ rows1167) : r ∈ blockRows := by
  rw [src1167] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src1168 : rows1168 = (r019456.drop 96).take 15 := by decide +kernel
theorem actual1168 (r : LabelGraph.Row) (hr : r ∈ rows1168) : r ∈ blockRows := by
  rw [src1168] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src1169 : rows1169 = (r019456.drop 111).take 15 := by decide +kernel
theorem actual1169 (r : LabelGraph.Row) (hr : r ∈ rows1169) : r ∈ blockRows := by
  rw [src1169] at hr
  exact chunk19456 (mem_slice rfl hr)

private theorem src1170 : rows1170 = (r019456.drop 126).take 2 ++ (r019584.drop 0).take 13 := by decide +kernel
theorem actual1170 (r : LabelGraph.Row) (hr : r ∈ rows1170) : r ∈ blockRows := by
  rw [src1170] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19456 (mem_slice rfl h)) (fun h => chunk19584 (mem_slice rfl h))

private theorem src1171 : rows1171 = (r019584.drop 13).take 15 := by decide +kernel
theorem actual1171 (r : LabelGraph.Row) (hr : r ∈ rows1171) : r ∈ blockRows := by
  rw [src1171] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1172 : rows1172 = (r019584.drop 28).take 7 := by decide +kernel
theorem actual1172 (r : LabelGraph.Row) (hr : r ∈ rows1172) : r ∈ blockRows := by
  rw [src1172] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1173 : rows1173 = (r019584.drop 35).take 15 := by decide +kernel
theorem actual1173 (r : LabelGraph.Row) (hr : r ∈ rows1173) : r ∈ blockRows := by
  rw [src1173] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1174 : rows1174 = (r019584.drop 50).take 11 := by decide +kernel
theorem actual1174 (r : LabelGraph.Row) (hr : r ∈ rows1174) : r ∈ blockRows := by
  rw [src1174] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1175 : rows1175 = (r019584.drop 61).take 12 := by decide +kernel
theorem actual1175 (r : LabelGraph.Row) (hr : r ∈ rows1175) : r ∈ blockRows := by
  rw [src1175] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1176 : rows1176 = (r019584.drop 73).take 18 := by decide +kernel
theorem actual1176 (r : LabelGraph.Row) (hr : r ∈ rows1176) : r ∈ blockRows := by
  rw [src1176] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1177 : rows1177 = (r019584.drop 91).take 15 := by decide +kernel
theorem actual1177 (r : LabelGraph.Row) (hr : r ∈ rows1177) : r ∈ blockRows := by
  rw [src1177] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1178 : rows1178 = (r019584.drop 106).take 12 := by decide +kernel
theorem actual1178 (r : LabelGraph.Row) (hr : r ∈ rows1178) : r ∈ blockRows := by
  rw [src1178] at hr
  exact chunk19584 (mem_slice rfl hr)

private theorem src1179 : rows1179 = (r019584.drop 118).take 10 ++ (r019712.drop 0).take 8 := by decide +kernel
theorem actual1179 (r : LabelGraph.Row) (hr : r ∈ rows1179) : r ∈ blockRows := by
  rw [src1179] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19584 (mem_slice rfl h)) (fun h => chunk19712 (mem_slice rfl h))

private theorem src1180 : rows1180 = (r019712.drop 8).take 15 := by decide +kernel
theorem actual1180 (r : LabelGraph.Row) (hr : r ∈ rows1180) : r ∈ blockRows := by
  rw [src1180] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src1181 : rows1181 = (r019712.drop 23).take 11 := by decide +kernel
theorem actual1181 (r : LabelGraph.Row) (hr : r ∈ rows1181) : r ∈ blockRows := by
  rw [src1181] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src1182 : rows1182 = (r019712.drop 34).take 15 := by decide +kernel
theorem actual1182 (r : LabelGraph.Row) (hr : r ∈ rows1182) : r ∈ blockRows := by
  rw [src1182] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src1183 : rows1183 = (r019712.drop 49).take 15 := by decide +kernel
theorem actual1183 (r : LabelGraph.Row) (hr : r ∈ rows1183) : r ∈ blockRows := by
  rw [src1183] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src1184 : rows1184 = (r019712.drop 64).take 11 := by decide +kernel
theorem actual1184 (r : LabelGraph.Row) (hr : r ∈ rows1184) : r ∈ blockRows := by
  rw [src1184] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src1185 : rows1185 = (r019712.drop 75).take 12 := by decide +kernel
theorem actual1185 (r : LabelGraph.Row) (hr : r ∈ rows1185) : r ∈ blockRows := by
  rw [src1185] at hr
  exact chunk19712 (mem_slice rfl hr)

private theorem src2316 : rows2316 = (r035968.drop 47).take 12 := by decide +kernel
theorem actual2316 (r : LabelGraph.Row) (hr : r ∈ rows2316) : r ∈ blockRows := by
  rw [src2316] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2317 : rows2317 = (r035968.drop 59).take 11 := by decide +kernel
theorem actual2317 (r : LabelGraph.Row) (hr : r ∈ rows2317) : r ∈ blockRows := by
  rw [src2317] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2318 : rows2318 = (r035968.drop 70).take 15 := by decide +kernel
theorem actual2318 (r : LabelGraph.Row) (hr : r ∈ rows2318) : r ∈ blockRows := by
  rw [src2318] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2319 : rows2319 = (r035968.drop 85).take 15 := by decide +kernel
theorem actual2319 (r : LabelGraph.Row) (hr : r ∈ rows2319) : r ∈ blockRows := by
  rw [src2319] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2320 : rows2320 = (r035968.drop 100).take 11 := by decide +kernel
theorem actual2320 (r : LabelGraph.Row) (hr : r ∈ rows2320) : r ∈ blockRows := by
  rw [src2320] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2321 : rows2321 = (r035968.drop 111).take 15 := by decide +kernel
theorem actual2321 (r : LabelGraph.Row) (hr : r ∈ rows2321) : r ∈ blockRows := by
  rw [src2321] at hr
  exact chunk35968 (mem_slice rfl hr)

private theorem src2322 : rows2322 = (r035968.drop 126).take 2 ++ (r036096.drop 0).take 16 := by decide +kernel
theorem actual2322 (r : LabelGraph.Row) (hr : r ∈ rows2322) : r ∈ blockRows := by
  rw [src2322] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk35968 (mem_slice rfl h)) (fun h => chunk36096 (mem_slice rfl h))

private theorem src2323 : rows2323 = (r036096.drop 16).take 12 := by decide +kernel
theorem actual2323 (r : LabelGraph.Row) (hr : r ∈ rows2323) : r ∈ blockRows := by
  rw [src2323] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2324 : rows2324 = (r036096.drop 28).take 15 := by decide +kernel
theorem actual2324 (r : LabelGraph.Row) (hr : r ∈ rows2324) : r ∈ blockRows := by
  rw [src2324] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2325 : rows2325 = (r036096.drop 43).take 18 := by decide +kernel
theorem actual2325 (r : LabelGraph.Row) (hr : r ∈ rows2325) : r ∈ blockRows := by
  rw [src2325] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2326 : rows2326 = (r036096.drop 61).take 12 := by decide +kernel
theorem actual2326 (r : LabelGraph.Row) (hr : r ∈ rows2326) : r ∈ blockRows := by
  rw [src2326] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2327 : rows2327 = (r036096.drop 73).take 11 := by decide +kernel
theorem actual2327 (r : LabelGraph.Row) (hr : r ∈ rows2327) : r ∈ blockRows := by
  rw [src2327] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2328 : rows2328 = (r036096.drop 84).take 15 := by decide +kernel
theorem actual2328 (r : LabelGraph.Row) (hr : r ∈ rows2328) : r ∈ blockRows := by
  rw [src2328] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2329 : rows2329 = (r036096.drop 99).take 7 := by decide +kernel
theorem actual2329 (r : LabelGraph.Row) (hr : r ∈ rows2329) : r ∈ blockRows := by
  rw [src2329] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2330 : rows2330 = (r036096.drop 106).take 15 := by decide +kernel
theorem actual2330 (r : LabelGraph.Row) (hr : r ∈ rows2330) : r ∈ blockRows := by
  rw [src2330] at hr
  exact chunk36096 (mem_slice rfl hr)

private theorem src2331 : rows2331 = (r036096.drop 121).take 7 ++ (r036224.drop 0).take 8 := by decide +kernel
theorem actual2331 (r : LabelGraph.Row) (hr : r ∈ rows2331) : r ∈ blockRows := by
  rw [src2331] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk36096 (mem_slice rfl h)) (fun h => chunk36224 (mem_slice rfl h))

private theorem src2332 : rows2332 = (r036224.drop 8).take 15 := by decide +kernel
theorem actual2332 (r : LabelGraph.Row) (hr : r ∈ rows2332) : r ∈ blockRows := by
  rw [src2332] at hr
  exact chunk36224 (mem_slice rfl hr)

private theorem src2333 : rows2333 = (r036224.drop 23).take 15 := by decide +kernel
theorem actual2333 (r : LabelGraph.Row) (hr : r ∈ rows2333) : r ∈ blockRows := by
  rw [src2333] at hr
  exact chunk36224 (mem_slice rfl hr)

private theorem src2334 : rows2334 = (r036224.drop 38).take 17 := by decide +kernel
theorem actual2334 (r : LabelGraph.Row) (hr : r ∈ rows2334) : r ∈ blockRows := by
  rw [src2334] at hr
  exact chunk36224 (mem_slice rfl hr)

private theorem src2335 : rows2335 = (r036224.drop 55).take 15 := by decide +kernel
theorem actual2335 (r : LabelGraph.Row) (hr : r ∈ rows2335) : r ∈ blockRows := by
  rw [src2335] at hr
  exact chunk36224 (mem_slice rfl hr)

private theorem src2336 : rows2336 = (r036224.drop 70).take 15 := by decide +kernel
theorem actual2336 (r : LabelGraph.Row) (hr : r ∈ rows2336) : r ∈ blockRows := by
  rw [src2336] at hr
  exact chunk36224 (mem_slice rfl hr)

theorem refl1165 : ∀ r ∈ rows1165, ∃ q ∈ rows2336, MirrorRow r q :=
  reflectRow_reached rows1165 rows2336 (by decide +kernel)

theorem refl1166 : ∀ r ∈ rows1166, ∃ q ∈ rows2335, MirrorRow r q :=
  reflectRow_reached rows1166 rows2335 (by decide +kernel)

theorem refl1167 : ∀ r ∈ rows1167, ∃ q ∈ rows2334, MirrorRow r q :=
  reflectRow_reached rows1167 rows2334 (by decide +kernel)

theorem refl1168 : ∀ r ∈ rows1168, ∃ q ∈ rows2333, MirrorRow r q :=
  reflectRow_reached rows1168 rows2333 (by decide +kernel)

theorem refl1169 : ∀ r ∈ rows1169, ∃ q ∈ rows2332, MirrorRow r q :=
  reflectRow_reached rows1169 rows2332 (by decide +kernel)

theorem refl1170 : ∀ r ∈ rows1170, ∃ q ∈ rows2331, MirrorRow r q :=
  reflectRow_reached rows1170 rows2331 (by decide +kernel)

theorem refl1171 : ∀ r ∈ rows1171, ∃ q ∈ rows2330, MirrorRow r q :=
  reflectRow_reached rows1171 rows2330 (by decide +kernel)

theorem refl1172 : ∀ r ∈ rows1172, ∃ q ∈ rows2329, MirrorRow r q :=
  reflectRow_reached rows1172 rows2329 (by decide +kernel)

theorem refl1173 : ∀ r ∈ rows1173, ∃ q ∈ rows2328, MirrorRow r q :=
  reflectRow_reached rows1173 rows2328 (by decide +kernel)

theorem refl1174 : ∀ r ∈ rows1174, ∃ q ∈ rows2327, MirrorRow r q :=
  reflectRow_reached rows1174 rows2327 (by decide +kernel)

theorem refl1175 : ∀ r ∈ rows1175, ∃ q ∈ rows2326, MirrorRow r q :=
  reflectRow_reached rows1175 rows2326 (by decide +kernel)

theorem refl1176 : ∀ r ∈ rows1176, ∃ q ∈ rows2325, MirrorRow r q :=
  reflectRow_reached rows1176 rows2325 (by decide +kernel)

theorem refl1177 : ∀ r ∈ rows1177, ∃ q ∈ rows2324, MirrorRow r q :=
  reflectRow_reached rows1177 rows2324 (by decide +kernel)

theorem refl1178 : ∀ r ∈ rows1178, ∃ q ∈ rows2323, MirrorRow r q :=
  reflectRow_reached rows1178 rows2323 (by decide +kernel)

theorem refl1179 : ∀ r ∈ rows1179, ∃ q ∈ rows2322, MirrorRow r q :=
  reflectRow_reached rows1179 rows2322 (by decide +kernel)

theorem refl1180 : ∀ r ∈ rows1180, ∃ q ∈ rows2321, MirrorRow r q :=
  reflectRow_reached rows1180 rows2321 (by decide +kernel)

theorem refl1181 : ∀ r ∈ rows1181, ∃ q ∈ rows2320, MirrorRow r q :=
  reflectRow_reached rows1181 rows2320 (by decide +kernel)

theorem refl1182 : ∀ r ∈ rows1182, ∃ q ∈ rows2319, MirrorRow r q :=
  reflectRow_reached rows1182 rows2319 (by decide +kernel)

theorem refl1183 : ∀ r ∈ rows1183, ∃ q ∈ rows2318, MirrorRow r q :=
  reflectRow_reached rows1183 rows2318 (by decide +kernel)

theorem refl1184 : ∀ r ∈ rows1184, ∃ q ∈ rows2317, MirrorRow r q :=
  reflectRow_reached rows1184 rows2317 (by decide +kernel)

theorem refl1185 : ∀ r ∈ rows1185, ∃ q ∈ rows2316, MirrorRow r q :=
  reflectRow_reached rows1185 rows2316 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1165 : RangePair 1165 1166 :=
  onePair 1165 (pair_covered ret_all_complete scope ranks1165 linked (by decide +kernel) 1165 22 (by decide)
    rows1165 rows2336 actual1165 actual2336 refl1165 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1165))

private theorem pair1166 : RangePair 1166 1167 :=
  onePair 1166 (pair_covered ret_all_complete scope ranks1166 linked (by decide +kernel) 1166 22 (by decide)
    rows1166 rows2335 actual1166 actual2335 refl1166 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1166))

private theorem pair1167 : RangePair 1167 1168 :=
  onePair 1167 (pair_covered ret_all_complete scope ranks1167 linked (by decide +kernel) 1167 22 (by decide)
    rows1167 rows2334 actual1167 actual2334 refl1167 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1167))

private theorem pair1168 : RangePair 1168 1169 :=
  onePair 1168 (pair_covered ret_all_complete scope ranks1168 linked (by decide +kernel) 1168 22 (by decide)
    rows1168 rows2333 actual1168 actual2333 refl1168 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1168))

private theorem pair1169 : RangePair 1169 1170 :=
  onePair 1169 (pair_covered ret_all_complete scope ranks1169 linked (by decide +kernel) 1169 22 (by decide)
    rows1169 rows2332 actual1169 actual2332 refl1169 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1169))

private theorem pair1170 : RangePair 1170 1171 :=
  onePair 1170 (pair_covered ret_all_complete scope ranks1170 linked (by decide +kernel) 1170 22 (by decide)
    rows1170 rows2331 actual1170 actual2331 refl1170 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1170))

private theorem pair1171 : RangePair 1171 1172 :=
  onePair 1171 (pair_covered ret_all_complete scope ranks1171 linked (by decide +kernel) 1171 22 (by decide)
    rows1171 rows2330 actual1171 actual2330 refl1171 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1171))

private theorem pair1172 : RangePair 1172 1173 :=
  onePair 1172 (pair_covered ret_all_complete scope ranks1172 linked (by decide +kernel) 1172 22 (by decide)
    rows1172 rows2329 actual1172 actual2329 refl1172 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1172))

private theorem pair1173 : RangePair 1173 1174 :=
  onePair 1173 (pair_covered ret_all_complete scope ranks1173 linked (by decide +kernel) 1173 22 (by decide)
    rows1173 rows2328 actual1173 actual2328 refl1173 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1173))

private theorem pair1174 : RangePair 1174 1175 :=
  onePair 1174 (pair_covered ret_all_complete scope ranks1174 linked (by decide +kernel) 1174 22 (by decide)
    rows1174 rows2327 actual1174 actual2327 refl1174 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1174))

private theorem pair1175 : RangePair 1175 1176 :=
  onePair 1175 (pair_covered ret_all_complete scope ranks1175 linked (by decide +kernel) 1175 22 (by decide)
    rows1175 rows2326 actual1175 actual2326 refl1175 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1175))

private theorem pair1176 : RangePair 1176 1177 :=
  onePair 1176 (pair_covered ret_all_complete scope ranks1176 linked (by decide +kernel) 1176 22 (by decide)
    rows1176 rows2325 actual1176 actual2325 refl1176 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1176))

private theorem pair1177 : RangePair 1177 1178 :=
  onePair 1177 (pair_covered ret_all_complete scope ranks1177 linked (by decide +kernel) 1177 22 (by decide)
    rows1177 rows2324 actual1177 actual2324 refl1177 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1177))

private theorem pair1178 : RangePair 1178 1179 :=
  onePair 1178 (pair_covered ret_all_complete scope ranks1178 linked (by decide +kernel) 1178 22 (by decide)
    rows1178 rows2323 actual1178 actual2323 refl1178 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1178))

private theorem pair1179 : RangePair 1179 1180 :=
  onePair 1179 (pair_covered ret_all_complete scope ranks1179 linked (by decide +kernel) 1179 22 (by decide)
    rows1179 rows2322 actual1179 actual2322 refl1179 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1179))

private theorem pair1180 : RangePair 1180 1181 :=
  onePair 1180 (pair_covered ret_all_complete scope ranks1180 linked (by decide +kernel) 1180 22 (by decide)
    rows1180 rows2321 actual1180 actual2321 refl1180 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1180))

private theorem pair1181 : RangePair 1181 1182 :=
  onePair 1181 (pair_covered ret_all_complete scope ranks1181 linked (by decide +kernel) 1181 22 (by decide)
    rows1181 rows2320 actual1181 actual2320 refl1181 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1181))

private theorem pair1182 : RangePair 1182 1183 :=
  onePair 1182 (pair_covered ret_all_complete scope ranks1182 linked (by decide +kernel) 1182 22 (by decide)
    rows1182 rows2319 actual1182 actual2319 refl1182 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1182))

private theorem pair1183 : RangePair 1183 1184 :=
  onePair 1183 (pair_covered ret_all_complete scope ranks1183 linked (by decide +kernel) 1183 22 (by decide)
    rows1183 rows2318 actual1183 actual2318 refl1183 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1183))

private theorem pair1184 : RangePair 1184 1185 :=
  onePair 1184 (pair_covered ret_all_complete scope ranks1184 linked (by decide +kernel) 1184 22 (by decide)
    rows1184 rows2317 actual1184 actual2317 refl1184 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1184))

private theorem pair1185 : RangePair 1185 1186 :=
  onePair 1185 (pair_covered ret_all_complete scope ranks1185 linked (by decide +kernel) 1185 22 (by decide)
    rows1185 rows2316 actual1185 actual2316 refl1185 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1185))

theorem complete : RangePair 1165 1186 := 
  (joinPair (joinPair (joinPair (joinPair pair1165 pair1166) (joinPair pair1167 (joinPair pair1168 pair1169))) (joinPair (joinPair pair1170 pair1171) (joinPair pair1172 (joinPair pair1173 pair1174)))) (joinPair (joinPair (joinPair pair1175 pair1176) (joinPair pair1177 (joinPair pair1178 pair1179))) (joinPair (joinPair pair1180 (joinPair pair1181 pair1182)) (joinPair pair1183 (joinPair pair1184 pair1185)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1165_1186
