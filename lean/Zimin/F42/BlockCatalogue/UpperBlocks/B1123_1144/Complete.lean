import Zimin.F42.BlockCatalogue.UpperBlocks.B1123_1144.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1123_1144
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk18816 {r : LabelGraph.Row} (h : r ∈ r018816) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk18944 {r : LabelGraph.Row} (h : r ∈ r018944) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19072 {r : LabelGraph.Row} (h : r ∈ r019072) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk19200 {r : LabelGraph.Row} (h : r ∈ r019200) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk36608 {r : LabelGraph.Row} (h : r ∈ r036608) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk36736 {r : LabelGraph.Row} (h : r ∈ r036736) : r ∈ blockRows := by
  have hs : r ∈ seg032768 := by
    simp only [seg032768, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))

private theorem chunk36864 {r : LabelGraph.Row} (h : r ∈ r036864) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src1123 : rows1123 = (r018816.drop 88).take 18 := by decide +kernel
theorem actual1123 (r : LabelGraph.Row) (hr : r ∈ rows1123) : r ∈ blockRows := by
  rw [src1123] at hr
  exact chunk18816 (mem_slice rfl hr)

private theorem src1124 : rows1124 = (r018816.drop 106).take 15 := by decide +kernel
theorem actual1124 (r : LabelGraph.Row) (hr : r ∈ rows1124) : r ∈ blockRows := by
  rw [src1124] at hr
  exact chunk18816 (mem_slice rfl hr)

private theorem src1125 : rows1125 = (r018816.drop 121).take 7 ++ (r018944.drop 0).take 5 := by decide +kernel
theorem actual1125 (r : LabelGraph.Row) (hr : r ∈ rows1125) : r ∈ blockRows := by
  rw [src1125] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk18816 (mem_slice rfl h)) (fun h => chunk18944 (mem_slice rfl h))

private theorem src1126 : rows1126 = (r018944.drop 5).take 18 := by decide +kernel
theorem actual1126 (r : LabelGraph.Row) (hr : r ∈ rows1126) : r ∈ blockRows := by
  rw [src1126] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1127 : rows1127 = (r018944.drop 23).take 15 := by decide +kernel
theorem actual1127 (r : LabelGraph.Row) (hr : r ∈ rows1127) : r ∈ blockRows := by
  rw [src1127] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1128 : rows1128 = (r018944.drop 38).take 11 := by decide +kernel
theorem actual1128 (r : LabelGraph.Row) (hr : r ∈ rows1128) : r ∈ blockRows := by
  rw [src1128] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1129 : rows1129 = (r018944.drop 49).take 15 := by decide +kernel
theorem actual1129 (r : LabelGraph.Row) (hr : r ∈ rows1129) : r ∈ blockRows := by
  rw [src1129] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1130 : rows1130 = (r018944.drop 64).take 15 := by decide +kernel
theorem actual1130 (r : LabelGraph.Row) (hr : r ∈ rows1130) : r ∈ blockRows := by
  rw [src1130] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1131 : rows1131 = (r018944.drop 79).take 11 := by decide +kernel
theorem actual1131 (r : LabelGraph.Row) (hr : r ∈ rows1131) : r ∈ blockRows := by
  rw [src1131] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1132 : rows1132 = (r018944.drop 90).take 12 := by decide +kernel
theorem actual1132 (r : LabelGraph.Row) (hr : r ∈ rows1132) : r ∈ blockRows := by
  rw [src1132] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1133 : rows1133 = (r018944.drop 102).take 18 := by decide +kernel
theorem actual1133 (r : LabelGraph.Row) (hr : r ∈ rows1133) : r ∈ blockRows := by
  rw [src1133] at hr
  exact chunk18944 (mem_slice rfl hr)

private theorem src1134 : rows1134 = (r018944.drop 120).take 8 ++ (r019072.drop 0).take 7 := by decide +kernel
theorem actual1134 (r : LabelGraph.Row) (hr : r ∈ rows1134) : r ∈ blockRows := by
  rw [src1134] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk18944 (mem_slice rfl h)) (fun h => chunk19072 (mem_slice rfl h))

private theorem src1135 : rows1135 = (r019072.drop 7).take 12 := by decide +kernel
theorem actual1135 (r : LabelGraph.Row) (hr : r ∈ rows1135) : r ∈ blockRows := by
  rw [src1135] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1136 : rows1136 = (r019072.drop 19).take 18 := by decide +kernel
theorem actual1136 (r : LabelGraph.Row) (hr : r ∈ rows1136) : r ∈ blockRows := by
  rw [src1136] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1137 : rows1137 = (r019072.drop 37).take 15 := by decide +kernel
theorem actual1137 (r : LabelGraph.Row) (hr : r ∈ rows1137) : r ∈ blockRows := by
  rw [src1137] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1138 : rows1138 = (r019072.drop 52).take 11 := by decide +kernel
theorem actual1138 (r : LabelGraph.Row) (hr : r ∈ rows1138) : r ∈ blockRows := by
  rw [src1138] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1139 : rows1139 = (r019072.drop 63).take 15 := by decide +kernel
theorem actual1139 (r : LabelGraph.Row) (hr : r ∈ rows1139) : r ∈ blockRows := by
  rw [src1139] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1140 : rows1140 = (r019072.drop 78).take 15 := by decide +kernel
theorem actual1140 (r : LabelGraph.Row) (hr : r ∈ rows1140) : r ∈ blockRows := by
  rw [src1140] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1141 : rows1141 = (r019072.drop 93).take 11 := by decide +kernel
theorem actual1141 (r : LabelGraph.Row) (hr : r ∈ rows1141) : r ∈ blockRows := by
  rw [src1141] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1142 : rows1142 = (r019072.drop 104).take 12 := by decide +kernel
theorem actual1142 (r : LabelGraph.Row) (hr : r ∈ rows1142) : r ∈ blockRows := by
  rw [src1142] at hr
  exact chunk19072 (mem_slice rfl hr)

private theorem src1143 : rows1143 = (r019072.drop 116).take 12 ++ (r019200.drop 0).take 6 := by decide +kernel
theorem actual1143 (r : LabelGraph.Row) (hr : r ∈ rows1143) : r ∈ blockRows := by
  rw [src1143] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk19072 (mem_slice rfl h)) (fun h => chunk19200 (mem_slice rfl h))

private theorem src2358 : rows2358 = (r036608.drop 0).take 18 := by decide +kernel
theorem actual2358 (r : LabelGraph.Row) (hr : r ∈ rows2358) : r ∈ blockRows := by
  rw [src2358] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2359 : rows2359 = (r036608.drop 18).take 12 := by decide +kernel
theorem actual2359 (r : LabelGraph.Row) (hr : r ∈ rows2359) : r ∈ blockRows := by
  rw [src2359] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2360 : rows2360 = (r036608.drop 30).take 11 := by decide +kernel
theorem actual2360 (r : LabelGraph.Row) (hr : r ∈ rows2360) : r ∈ blockRows := by
  rw [src2360] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2361 : rows2361 = (r036608.drop 41).take 15 := by decide +kernel
theorem actual2361 (r : LabelGraph.Row) (hr : r ∈ rows2361) : r ∈ blockRows := by
  rw [src2361] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2362 : rows2362 = (r036608.drop 56).take 15 := by decide +kernel
theorem actual2362 (r : LabelGraph.Row) (hr : r ∈ rows2362) : r ∈ blockRows := by
  rw [src2362] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2363 : rows2363 = (r036608.drop 71).take 11 := by decide +kernel
theorem actual2363 (r : LabelGraph.Row) (hr : r ∈ rows2363) : r ∈ blockRows := by
  rw [src2363] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2364 : rows2364 = (r036608.drop 82).take 15 := by decide +kernel
theorem actual2364 (r : LabelGraph.Row) (hr : r ∈ rows2364) : r ∈ blockRows := by
  rw [src2364] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2365 : rows2365 = (r036608.drop 97).take 18 := by decide +kernel
theorem actual2365 (r : LabelGraph.Row) (hr : r ∈ rows2365) : r ∈ blockRows := by
  rw [src2365] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2366 : rows2366 = (r036608.drop 115).take 12 := by decide +kernel
theorem actual2366 (r : LabelGraph.Row) (hr : r ∈ rows2366) : r ∈ blockRows := by
  rw [src2366] at hr
  exact chunk36608 (mem_slice rfl hr)

private theorem src2367 : rows2367 = (r036608.drop 127).take 1 ++ (r036736.drop 0).take 14 := by decide +kernel
theorem actual2367 (r : LabelGraph.Row) (hr : r ∈ rows2367) : r ∈ blockRows := by
  rw [src2367] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk36608 (mem_slice rfl h)) (fun h => chunk36736 (mem_slice rfl h))

private theorem src2368 : rows2368 = (r036736.drop 14).take 18 := by decide +kernel
theorem actual2368 (r : LabelGraph.Row) (hr : r ∈ rows2368) : r ∈ blockRows := by
  rw [src2368] at hr
  exact chunk36736 (mem_slice rfl hr)

private theorem src2369 : rows2369 = (r036736.drop 32).take 12 := by decide +kernel
theorem actual2369 (r : LabelGraph.Row) (hr : r ∈ rows2369) : r ∈ blockRows := by
  rw [src2369] at hr
  exact chunk36736 (mem_slice rfl hr)

private theorem src2370 : rows2370 = (r036736.drop 44).take 11 := by decide +kernel
theorem actual2370 (r : LabelGraph.Row) (hr : r ∈ rows2370) : r ∈ blockRows := by
  rw [src2370] at hr
  exact chunk36736 (mem_slice rfl hr)

private theorem src2371 : rows2371 = (r036736.drop 55).take 15 := by decide +kernel
theorem actual2371 (r : LabelGraph.Row) (hr : r ∈ rows2371) : r ∈ blockRows := by
  rw [src2371] at hr
  exact chunk36736 (mem_slice rfl hr)

private theorem src2372 : rows2372 = (r036736.drop 70).take 15 := by decide +kernel
theorem actual2372 (r : LabelGraph.Row) (hr : r ∈ rows2372) : r ∈ blockRows := by
  rw [src2372] at hr
  exact chunk36736 (mem_slice rfl hr)

private theorem src2373 : rows2373 = (r036736.drop 85).take 11 := by decide +kernel
theorem actual2373 (r : LabelGraph.Row) (hr : r ∈ rows2373) : r ∈ blockRows := by
  rw [src2373] at hr
  exact chunk36736 (mem_slice rfl hr)

private theorem src2374 : rows2374 = (r036736.drop 96).take 15 := by decide +kernel
theorem actual2374 (r : LabelGraph.Row) (hr : r ∈ rows2374) : r ∈ blockRows := by
  rw [src2374] at hr
  exact chunk36736 (mem_slice rfl hr)

private theorem src2375 : rows2375 = (r036736.drop 111).take 17 ++ (r036864.drop 0).take 1 := by decide +kernel
theorem actual2375 (r : LabelGraph.Row) (hr : r ∈ rows2375) : r ∈ blockRows := by
  rw [src2375] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk36736 (mem_slice rfl h)) (fun h => chunk36864 (mem_slice rfl h))

private theorem src2376 : rows2376 = (r036864.drop 1).take 12 := by decide +kernel
theorem actual2376 (r : LabelGraph.Row) (hr : r ∈ rows2376) : r ∈ blockRows := by
  rw [src2376] at hr
  exact chunk36864 (mem_slice rfl hr)

private theorem src2377 : rows2377 = (r036864.drop 13).take 15 := by decide +kernel
theorem actual2377 (r : LabelGraph.Row) (hr : r ∈ rows2377) : r ∈ blockRows := by
  rw [src2377] at hr
  exact chunk36864 (mem_slice rfl hr)

private theorem src2378 : rows2378 = (r036864.drop 28).take 18 := by decide +kernel
theorem actual2378 (r : LabelGraph.Row) (hr : r ∈ rows2378) : r ∈ blockRows := by
  rw [src2378] at hr
  exact chunk36864 (mem_slice rfl hr)

theorem refl1123 : ∀ r ∈ rows1123, ∃ q ∈ rows2378, MirrorRow r q :=
  reflectRow_reached rows1123 rows2378 (by decide +kernel)

theorem refl1124 : ∀ r ∈ rows1124, ∃ q ∈ rows2377, MirrorRow r q :=
  reflectRow_reached rows1124 rows2377 (by decide +kernel)

theorem refl1125 : ∀ r ∈ rows1125, ∃ q ∈ rows2376, MirrorRow r q :=
  reflectRow_reached rows1125 rows2376 (by decide +kernel)

theorem refl1126 : ∀ r ∈ rows1126, ∃ q ∈ rows2375, MirrorRow r q :=
  reflectRow_reached rows1126 rows2375 (by decide +kernel)

theorem refl1127 : ∀ r ∈ rows1127, ∃ q ∈ rows2374, MirrorRow r q :=
  reflectRow_reached rows1127 rows2374 (by decide +kernel)

theorem refl1128 : ∀ r ∈ rows1128, ∃ q ∈ rows2373, MirrorRow r q :=
  reflectRow_reached rows1128 rows2373 (by decide +kernel)

theorem refl1129 : ∀ r ∈ rows1129, ∃ q ∈ rows2372, MirrorRow r q :=
  reflectRow_reached rows1129 rows2372 (by decide +kernel)

theorem refl1130 : ∀ r ∈ rows1130, ∃ q ∈ rows2371, MirrorRow r q :=
  reflectRow_reached rows1130 rows2371 (by decide +kernel)

theorem refl1131 : ∀ r ∈ rows1131, ∃ q ∈ rows2370, MirrorRow r q :=
  reflectRow_reached rows1131 rows2370 (by decide +kernel)

theorem refl1132 : ∀ r ∈ rows1132, ∃ q ∈ rows2369, MirrorRow r q :=
  reflectRow_reached rows1132 rows2369 (by decide +kernel)

theorem refl1133 : ∀ r ∈ rows1133, ∃ q ∈ rows2368, MirrorRow r q :=
  reflectRow_reached rows1133 rows2368 (by decide +kernel)

theorem refl1134 : ∀ r ∈ rows1134, ∃ q ∈ rows2367, MirrorRow r q :=
  reflectRow_reached rows1134 rows2367 (by decide +kernel)

theorem refl1135 : ∀ r ∈ rows1135, ∃ q ∈ rows2366, MirrorRow r q :=
  reflectRow_reached rows1135 rows2366 (by decide +kernel)

theorem refl1136 : ∀ r ∈ rows1136, ∃ q ∈ rows2365, MirrorRow r q :=
  reflectRow_reached rows1136 rows2365 (by decide +kernel)

theorem refl1137 : ∀ r ∈ rows1137, ∃ q ∈ rows2364, MirrorRow r q :=
  reflectRow_reached rows1137 rows2364 (by decide +kernel)

theorem refl1138 : ∀ r ∈ rows1138, ∃ q ∈ rows2363, MirrorRow r q :=
  reflectRow_reached rows1138 rows2363 (by decide +kernel)

theorem refl1139 : ∀ r ∈ rows1139, ∃ q ∈ rows2362, MirrorRow r q :=
  reflectRow_reached rows1139 rows2362 (by decide +kernel)

theorem refl1140 : ∀ r ∈ rows1140, ∃ q ∈ rows2361, MirrorRow r q :=
  reflectRow_reached rows1140 rows2361 (by decide +kernel)

theorem refl1141 : ∀ r ∈ rows1141, ∃ q ∈ rows2360, MirrorRow r q :=
  reflectRow_reached rows1141 rows2360 (by decide +kernel)

theorem refl1142 : ∀ r ∈ rows1142, ∃ q ∈ rows2359, MirrorRow r q :=
  reflectRow_reached rows1142 rows2359 (by decide +kernel)

theorem refl1143 : ∀ r ∈ rows1143, ∃ q ∈ rows2358, MirrorRow r q :=
  reflectRow_reached rows1143 rows2358 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1123 : RangePair 1123 1124 :=
  onePair 1123 (pair_covered ret_all_complete scope ranks1123 linked (by decide +kernel) 1123 22 (by decide)
    rows1123 rows2378 actual1123 actual2378 refl1123 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1123))

private theorem pair1124 : RangePair 1124 1125 :=
  onePair 1124 (pair_covered ret_all_complete scope ranks1124 linked (by decide +kernel) 1124 22 (by decide)
    rows1124 rows2377 actual1124 actual2377 refl1124 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1124))

private theorem pair1125 : RangePair 1125 1126 :=
  onePair 1125 (pair_covered ret_all_complete scope ranks1125 linked (by decide +kernel) 1125 22 (by decide)
    rows1125 rows2376 actual1125 actual2376 refl1125 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1125))

private theorem pair1126 : RangePair 1126 1127 :=
  onePair 1126 (pair_covered ret_all_complete scope ranks1126 linked (by decide +kernel) 1126 22 (by decide)
    rows1126 rows2375 actual1126 actual2375 refl1126 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1126))

private theorem pair1127 : RangePair 1127 1128 :=
  onePair 1127 (pair_covered ret_all_complete scope ranks1127 linked (by decide +kernel) 1127 22 (by decide)
    rows1127 rows2374 actual1127 actual2374 refl1127 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1127))

private theorem pair1128 : RangePair 1128 1129 :=
  onePair 1128 (pair_covered ret_all_complete scope ranks1128 linked (by decide +kernel) 1128 22 (by decide)
    rows1128 rows2373 actual1128 actual2373 refl1128 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1128))

private theorem pair1129 : RangePair 1129 1130 :=
  onePair 1129 (pair_covered ret_all_complete scope ranks1129 linked (by decide +kernel) 1129 22 (by decide)
    rows1129 rows2372 actual1129 actual2372 refl1129 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1129))

private theorem pair1130 : RangePair 1130 1131 :=
  onePair 1130 (pair_covered ret_all_complete scope ranks1130 linked (by decide +kernel) 1130 22 (by decide)
    rows1130 rows2371 actual1130 actual2371 refl1130 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1130))

private theorem pair1131 : RangePair 1131 1132 :=
  onePair 1131 (pair_covered ret_all_complete scope ranks1131 linked (by decide +kernel) 1131 22 (by decide)
    rows1131 rows2370 actual1131 actual2370 refl1131 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1131))

private theorem pair1132 : RangePair 1132 1133 :=
  onePair 1132 (pair_covered ret_all_complete scope ranks1132 linked (by decide +kernel) 1132 22 (by decide)
    rows1132 rows2369 actual1132 actual2369 refl1132 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1132))

private theorem pair1133 : RangePair 1133 1134 :=
  onePair 1133 (pair_covered ret_all_complete scope ranks1133 linked (by decide +kernel) 1133 22 (by decide)
    rows1133 rows2368 actual1133 actual2368 refl1133 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1133))

private theorem pair1134 : RangePair 1134 1135 :=
  onePair 1134 (pair_covered ret_all_complete scope ranks1134 linked (by decide +kernel) 1134 22 (by decide)
    rows1134 rows2367 actual1134 actual2367 refl1134 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1134))

private theorem pair1135 : RangePair 1135 1136 :=
  onePair 1135 (pair_covered ret_all_complete scope ranks1135 linked (by decide +kernel) 1135 22 (by decide)
    rows1135 rows2366 actual1135 actual2366 refl1135 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1135))

private theorem pair1136 : RangePair 1136 1137 :=
  onePair 1136 (pair_covered ret_all_complete scope ranks1136 linked (by decide +kernel) 1136 22 (by decide)
    rows1136 rows2365 actual1136 actual2365 refl1136 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1136))

private theorem pair1137 : RangePair 1137 1138 :=
  onePair 1137 (pair_covered ret_all_complete scope ranks1137 linked (by decide +kernel) 1137 22 (by decide)
    rows1137 rows2364 actual1137 actual2364 refl1137 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1137))

private theorem pair1138 : RangePair 1138 1139 :=
  onePair 1138 (pair_covered ret_all_complete scope ranks1138 linked (by decide +kernel) 1138 22 (by decide)
    rows1138 rows2363 actual1138 actual2363 refl1138 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1138))

private theorem pair1139 : RangePair 1139 1140 :=
  onePair 1139 (pair_covered ret_all_complete scope ranks1139 linked (by decide +kernel) 1139 22 (by decide)
    rows1139 rows2362 actual1139 actual2362 refl1139 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1139))

private theorem pair1140 : RangePair 1140 1141 :=
  onePair 1140 (pair_covered ret_all_complete scope ranks1140 linked (by decide +kernel) 1140 22 (by decide)
    rows1140 rows2361 actual1140 actual2361 refl1140 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1140))

private theorem pair1141 : RangePair 1141 1142 :=
  onePair 1141 (pair_covered ret_all_complete scope ranks1141 linked (by decide +kernel) 1141 22 (by decide)
    rows1141 rows2360 actual1141 actual2360 refl1141 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1141))

private theorem pair1142 : RangePair 1142 1143 :=
  onePair 1142 (pair_covered ret_all_complete scope ranks1142 linked (by decide +kernel) 1142 22 (by decide)
    rows1142 rows2359 actual1142 actual2359 refl1142 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1142))

private theorem pair1143 : RangePair 1143 1144 :=
  onePair 1143 (pair_covered ret_all_complete scope ranks1143 linked (by decide +kernel) 1143 22 (by decide)
    rows1143 rows2358 actual1143 actual2358 refl1143 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1143))

theorem complete : RangePair 1123 1144 := 
  (joinPair (joinPair (joinPair (joinPair pair1123 pair1124) (joinPair pair1125 (joinPair pair1126 pair1127))) (joinPair (joinPair pair1128 pair1129) (joinPair pair1130 (joinPair pair1131 pair1132)))) (joinPair (joinPair (joinPair pair1133 pair1134) (joinPair pair1135 (joinPair pair1136 pair1137))) (joinPair (joinPair pair1138 (joinPair pair1139 pair1140)) (joinPair pair1141 (joinPair pair1142 pair1143)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1123_1144
