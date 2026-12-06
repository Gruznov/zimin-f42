import Zimin.F42.BlockCatalogue.UpperBlocks.B1084_1103.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1084_1103
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk18304 {r : LabelGraph.Row} (h : r ∈ r018304) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk18432 {r : LabelGraph.Row} (h : r ∈ r018432) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk18560 {r : LabelGraph.Row} (h : r ∈ r018560) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk37120 {r : LabelGraph.Row} (h : r ∈ r037120) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk37248 {r : LabelGraph.Row} (h : r ∈ r037248) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk37376 {r : LabelGraph.Row} (h : r ∈ r037376) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src1084 : rows1084 = (r018304.drop 51).take 14 := by decide +kernel
theorem actual1084 (r : LabelGraph.Row) (hr : r ∈ rows1084) : r ∈ blockRows := by
  rw [src1084] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src1085 : rows1085 = (r018304.drop 65).take 14 := by decide +kernel
theorem actual1085 (r : LabelGraph.Row) (hr : r ∈ rows1085) : r ∈ blockRows := by
  rw [src1085] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src1086 : rows1086 = (r018304.drop 79).take 14 := by decide +kernel
theorem actual1086 (r : LabelGraph.Row) (hr : r ∈ rows1086) : r ∈ blockRows := by
  rw [src1086] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src1087 : rows1087 = (r018304.drop 93).take 12 := by decide +kernel
theorem actual1087 (r : LabelGraph.Row) (hr : r ∈ rows1087) : r ∈ blockRows := by
  rw [src1087] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src1088 : rows1088 = (r018304.drop 105).take 15 := by decide +kernel
theorem actual1088 (r : LabelGraph.Row) (hr : r ∈ rows1088) : r ∈ blockRows := by
  rw [src1088] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src1089 : rows1089 = (r018304.drop 120).take 8 ++ (r018432.drop 0).take 7 := by decide +kernel
theorem actual1089 (r : LabelGraph.Row) (hr : r ∈ rows1089) : r ∈ blockRows := by
  rw [src1089] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk18304 (mem_slice rfl h)) (fun h => chunk18432 (mem_slice rfl h))

private theorem src1090 : rows1090 = (r018432.drop 7).take 15 := by decide +kernel
theorem actual1090 (r : LabelGraph.Row) (hr : r ∈ rows1090) : r ∈ blockRows := by
  rw [src1090] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1091 : rows1091 = (r018432.drop 22).take 15 := by decide +kernel
theorem actual1091 (r : LabelGraph.Row) (hr : r ∈ rows1091) : r ∈ blockRows := by
  rw [src1091] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1092 : rows1092 = (r018432.drop 37).take 11 := by decide +kernel
theorem actual1092 (r : LabelGraph.Row) (hr : r ∈ rows1092) : r ∈ blockRows := by
  rw [src1092] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1093 : rows1093 = (r018432.drop 48).take 17 := by decide +kernel
theorem actual1093 (r : LabelGraph.Row) (hr : r ∈ rows1093) : r ∈ blockRows := by
  rw [src1093] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1094 : rows1094 = (r018432.drop 65).take 15 := by decide +kernel
theorem actual1094 (r : LabelGraph.Row) (hr : r ∈ rows1094) : r ∈ blockRows := by
  rw [src1094] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1095 : rows1095 = (r018432.drop 80).take 15 := by decide +kernel
theorem actual1095 (r : LabelGraph.Row) (hr : r ∈ rows1095) : r ∈ blockRows := by
  rw [src1095] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1096 : rows1096 = (r018432.drop 95).take 15 := by decide +kernel
theorem actual1096 (r : LabelGraph.Row) (hr : r ∈ rows1096) : r ∈ blockRows := by
  rw [src1096] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1097 : rows1097 = (r018432.drop 110).take 15 := by decide +kernel
theorem actual1097 (r : LabelGraph.Row) (hr : r ∈ rows1097) : r ∈ blockRows := by
  rw [src1097] at hr
  exact chunk18432 (mem_slice rfl hr)

private theorem src1098 : rows1098 = (r018432.drop 125).take 3 ++ (r018560.drop 0).take 8 := by decide +kernel
theorem actual1098 (r : LabelGraph.Row) (hr : r ∈ rows1098) : r ∈ blockRows := by
  rw [src1098] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk18432 (mem_slice rfl h)) (fun h => chunk18560 (mem_slice rfl h))

private theorem src1099 : rows1099 = (r018560.drop 8).take 12 := by decide +kernel
theorem actual1099 (r : LabelGraph.Row) (hr : r ∈ rows1099) : r ∈ blockRows := by
  rw [src1099] at hr
  exact chunk18560 (mem_slice rfl hr)

private theorem src1100 : rows1100 = (r018560.drop 20).take 15 := by decide +kernel
theorem actual1100 (r : LabelGraph.Row) (hr : r ∈ rows1100) : r ∈ blockRows := by
  rw [src1100] at hr
  exact chunk18560 (mem_slice rfl hr)

private theorem src1101 : rows1101 = (r018560.drop 35).take 15 := by decide +kernel
theorem actual1101 (r : LabelGraph.Row) (hr : r ∈ rows1101) : r ∈ blockRows := by
  rw [src1101] at hr
  exact chunk18560 (mem_slice rfl hr)

private theorem src1102 : rows1102 = (r018560.drop 50).take 15 := by decide +kernel
theorem actual1102 (r : LabelGraph.Row) (hr : r ∈ rows1102) : r ∈ blockRows := by
  rw [src1102] at hr
  exact chunk18560 (mem_slice rfl hr)

private theorem src2399 : rows2399 = (r037120.drop 69).take 15 := by decide +kernel
theorem actual2399 (r : LabelGraph.Row) (hr : r ∈ rows2399) : r ∈ blockRows := by
  rw [src2399] at hr
  exact chunk37120 (mem_slice rfl hr)

private theorem src2400 : rows2400 = (r037120.drop 84).take 15 := by decide +kernel
theorem actual2400 (r : LabelGraph.Row) (hr : r ∈ rows2400) : r ∈ blockRows := by
  rw [src2400] at hr
  exact chunk37120 (mem_slice rfl hr)

private theorem src2401 : rows2401 = (r037120.drop 99).take 15 := by decide +kernel
theorem actual2401 (r : LabelGraph.Row) (hr : r ∈ rows2401) : r ∈ blockRows := by
  rw [src2401] at hr
  exact chunk37120 (mem_slice rfl hr)

private theorem src2402 : rows2402 = (r037120.drop 114).take 12 := by decide +kernel
theorem actual2402 (r : LabelGraph.Row) (hr : r ∈ rows2402) : r ∈ blockRows := by
  rw [src2402] at hr
  exact chunk37120 (mem_slice rfl hr)

private theorem src2403 : rows2403 = (r037120.drop 126).take 2 ++ (r037248.drop 0).take 9 := by decide +kernel
theorem actual2403 (r : LabelGraph.Row) (hr : r ∈ rows2403) : r ∈ blockRows := by
  rw [src2403] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk37120 (mem_slice rfl h)) (fun h => chunk37248 (mem_slice rfl h))

private theorem src2404 : rows2404 = (r037248.drop 9).take 15 := by decide +kernel
theorem actual2404 (r : LabelGraph.Row) (hr : r ∈ rows2404) : r ∈ blockRows := by
  rw [src2404] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2405 : rows2405 = (r037248.drop 24).take 15 := by decide +kernel
theorem actual2405 (r : LabelGraph.Row) (hr : r ∈ rows2405) : r ∈ blockRows := by
  rw [src2405] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2406 : rows2406 = (r037248.drop 39).take 15 := by decide +kernel
theorem actual2406 (r : LabelGraph.Row) (hr : r ∈ rows2406) : r ∈ blockRows := by
  rw [src2406] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2407 : rows2407 = (r037248.drop 54).take 15 := by decide +kernel
theorem actual2407 (r : LabelGraph.Row) (hr : r ∈ rows2407) : r ∈ blockRows := by
  rw [src2407] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2408 : rows2408 = (r037248.drop 69).take 17 := by decide +kernel
theorem actual2408 (r : LabelGraph.Row) (hr : r ∈ rows2408) : r ∈ blockRows := by
  rw [src2408] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2409 : rows2409 = (r037248.drop 86).take 11 := by decide +kernel
theorem actual2409 (r : LabelGraph.Row) (hr : r ∈ rows2409) : r ∈ blockRows := by
  rw [src2409] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2410 : rows2410 = (r037248.drop 97).take 15 := by decide +kernel
theorem actual2410 (r : LabelGraph.Row) (hr : r ∈ rows2410) : r ∈ blockRows := by
  rw [src2410] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2411 : rows2411 = (r037248.drop 112).take 15 := by decide +kernel
theorem actual2411 (r : LabelGraph.Row) (hr : r ∈ rows2411) : r ∈ blockRows := by
  rw [src2411] at hr
  exact chunk37248 (mem_slice rfl hr)

private theorem src2412 : rows2412 = (r037248.drop 127).take 1 ++ (r037376.drop 0).take 14 := by decide +kernel
theorem actual2412 (r : LabelGraph.Row) (hr : r ∈ rows2412) : r ∈ blockRows := by
  rw [src2412] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk37248 (mem_slice rfl h)) (fun h => chunk37376 (mem_slice rfl h))

private theorem src2413 : rows2413 = (r037376.drop 14).take 15 := by decide +kernel
theorem actual2413 (r : LabelGraph.Row) (hr : r ∈ rows2413) : r ∈ blockRows := by
  rw [src2413] at hr
  exact chunk37376 (mem_slice rfl hr)

private theorem src2414 : rows2414 = (r037376.drop 29).take 12 := by decide +kernel
theorem actual2414 (r : LabelGraph.Row) (hr : r ∈ rows2414) : r ∈ blockRows := by
  rw [src2414] at hr
  exact chunk37376 (mem_slice rfl hr)

private theorem src2415 : rows2415 = (r037376.drop 41).take 14 := by decide +kernel
theorem actual2415 (r : LabelGraph.Row) (hr : r ∈ rows2415) : r ∈ blockRows := by
  rw [src2415] at hr
  exact chunk37376 (mem_slice rfl hr)

private theorem src2416 : rows2416 = (r037376.drop 55).take 14 := by decide +kernel
theorem actual2416 (r : LabelGraph.Row) (hr : r ∈ rows2416) : r ∈ blockRows := by
  rw [src2416] at hr
  exact chunk37376 (mem_slice rfl hr)

private theorem src2417 : rows2417 = (r037376.drop 69).take 14 := by decide +kernel
theorem actual2417 (r : LabelGraph.Row) (hr : r ∈ rows2417) : r ∈ blockRows := by
  rw [src2417] at hr
  exact chunk37376 (mem_slice rfl hr)

theorem refl1084 : ∀ r ∈ rows1084, ∃ q ∈ rows2417, MirrorRow r q :=
  reflectRow_reached rows1084 rows2417 (by decide +kernel)

theorem refl1085 : ∀ r ∈ rows1085, ∃ q ∈ rows2416, MirrorRow r q :=
  reflectRow_reached rows1085 rows2416 (by decide +kernel)

theorem refl1086 : ∀ r ∈ rows1086, ∃ q ∈ rows2415, MirrorRow r q :=
  reflectRow_reached rows1086 rows2415 (by decide +kernel)

theorem refl1087 : ∀ r ∈ rows1087, ∃ q ∈ rows2414, MirrorRow r q :=
  reflectRow_reached rows1087 rows2414 (by decide +kernel)

theorem refl1088 : ∀ r ∈ rows1088, ∃ q ∈ rows2413, MirrorRow r q :=
  reflectRow_reached rows1088 rows2413 (by decide +kernel)

theorem refl1089 : ∀ r ∈ rows1089, ∃ q ∈ rows2412, MirrorRow r q :=
  reflectRow_reached rows1089 rows2412 (by decide +kernel)

theorem refl1090 : ∀ r ∈ rows1090, ∃ q ∈ rows2411, MirrorRow r q :=
  reflectRow_reached rows1090 rows2411 (by decide +kernel)

theorem refl1091 : ∀ r ∈ rows1091, ∃ q ∈ rows2410, MirrorRow r q :=
  reflectRow_reached rows1091 rows2410 (by decide +kernel)

theorem refl1092 : ∀ r ∈ rows1092, ∃ q ∈ rows2409, MirrorRow r q :=
  reflectRow_reached rows1092 rows2409 (by decide +kernel)

theorem refl1093 : ∀ r ∈ rows1093, ∃ q ∈ rows2408, MirrorRow r q :=
  reflectRow_reached rows1093 rows2408 (by decide +kernel)

theorem refl1094 : ∀ r ∈ rows1094, ∃ q ∈ rows2407, MirrorRow r q :=
  reflectRow_reached rows1094 rows2407 (by decide +kernel)

theorem refl1095 : ∀ r ∈ rows1095, ∃ q ∈ rows2406, MirrorRow r q :=
  reflectRow_reached rows1095 rows2406 (by decide +kernel)

theorem refl1096 : ∀ r ∈ rows1096, ∃ q ∈ rows2405, MirrorRow r q :=
  reflectRow_reached rows1096 rows2405 (by decide +kernel)

theorem refl1097 : ∀ r ∈ rows1097, ∃ q ∈ rows2404, MirrorRow r q :=
  reflectRow_reached rows1097 rows2404 (by decide +kernel)

theorem refl1098 : ∀ r ∈ rows1098, ∃ q ∈ rows2403, MirrorRow r q :=
  reflectRow_reached rows1098 rows2403 (by decide +kernel)

theorem refl1099 : ∀ r ∈ rows1099, ∃ q ∈ rows2402, MirrorRow r q :=
  reflectRow_reached rows1099 rows2402 (by decide +kernel)

theorem refl1100 : ∀ r ∈ rows1100, ∃ q ∈ rows2401, MirrorRow r q :=
  reflectRow_reached rows1100 rows2401 (by decide +kernel)

theorem refl1101 : ∀ r ∈ rows1101, ∃ q ∈ rows2400, MirrorRow r q :=
  reflectRow_reached rows1101 rows2400 (by decide +kernel)

theorem refl1102 : ∀ r ∈ rows1102, ∃ q ∈ rows2399, MirrorRow r q :=
  reflectRow_reached rows1102 rows2399 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1084 : RangePair 1084 1085 :=
  onePair 1084 (pair_covered ret_all_complete scope ranks1084 linked (by decide +kernel) 1084 22 (by decide)
    rows1084 rows2417 actual1084 actual2417 refl1084 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1084))

private theorem pair1085 : RangePair 1085 1086 :=
  onePair 1085 (pair_covered ret_all_complete scope ranks1085 linked (by decide +kernel) 1085 22 (by decide)
    rows1085 rows2416 actual1085 actual2416 refl1085 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1085))

private theorem pair1086 : RangePair 1086 1087 :=
  onePair 1086 (pair_covered ret_all_complete scope ranks1086 linked (by decide +kernel) 1086 22 (by decide)
    rows1086 rows2415 actual1086 actual2415 refl1086 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1086))

private theorem pair1087 : RangePair 1087 1088 :=
  onePair 1087 (pair_covered ret_all_complete scope ranks1087 linked (by decide +kernel) 1087 22 (by decide)
    rows1087 rows2414 actual1087 actual2414 refl1087 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1087))

private theorem pair1088 : RangePair 1088 1089 :=
  onePair 1088 (pair_covered ret_all_complete scope ranks1088 linked (by decide +kernel) 1088 22 (by decide)
    rows1088 rows2413 actual1088 actual2413 refl1088 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1088))

private theorem pair1089 : RangePair 1089 1090 :=
  onePair 1089 (pair_covered ret_all_complete scope ranks1089 linked (by decide +kernel) 1089 22 (by decide)
    rows1089 rows2412 actual1089 actual2412 refl1089 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1089))

private theorem pair1090 : RangePair 1090 1091 :=
  onePair 1090 (pair_covered ret_all_complete scope ranks1090 linked (by decide +kernel) 1090 22 (by decide)
    rows1090 rows2411 actual1090 actual2411 refl1090 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1090))

private theorem pair1091 : RangePair 1091 1092 :=
  onePair 1091 (pair_covered ret_all_complete scope ranks1091 linked (by decide +kernel) 1091 22 (by decide)
    rows1091 rows2410 actual1091 actual2410 refl1091 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1091))

private theorem pair1092 : RangePair 1092 1093 :=
  onePair 1092 (pair_covered ret_all_complete scope ranks1092 linked (by decide +kernel) 1092 22 (by decide)
    rows1092 rows2409 actual1092 actual2409 refl1092 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1092))

private theorem pair1093 : RangePair 1093 1094 :=
  onePair 1093 (pair_covered ret_all_complete scope ranks1093 linked (by decide +kernel) 1093 22 (by decide)
    rows1093 rows2408 actual1093 actual2408 refl1093 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1093))

private theorem pair1094 : RangePair 1094 1095 :=
  onePair 1094 (pair_covered ret_all_complete scope ranks1094 linked (by decide +kernel) 1094 22 (by decide)
    rows1094 rows2407 actual1094 actual2407 refl1094 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1094))

private theorem pair1095 : RangePair 1095 1096 :=
  onePair 1095 (pair_covered ret_all_complete scope ranks1095 linked (by decide +kernel) 1095 22 (by decide)
    rows1095 rows2406 actual1095 actual2406 refl1095 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1095))

private theorem pair1096 : RangePair 1096 1097 :=
  onePair 1096 (pair_covered ret_all_complete scope ranks1096 linked (by decide +kernel) 1096 22 (by decide)
    rows1096 rows2405 actual1096 actual2405 refl1096 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1096))

private theorem pair1097 : RangePair 1097 1098 :=
  onePair 1097 (pair_covered ret_all_complete scope ranks1097 linked (by decide +kernel) 1097 22 (by decide)
    rows1097 rows2404 actual1097 actual2404 refl1097 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1097))

private theorem pair1098 : RangePair 1098 1099 :=
  onePair 1098 (pair_covered ret_all_complete scope ranks1098 linked (by decide +kernel) 1098 22 (by decide)
    rows1098 rows2403 actual1098 actual2403 refl1098 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1098))

private theorem pair1099 : RangePair 1099 1100 :=
  onePair 1099 (pair_covered ret_all_complete scope ranks1099 linked (by decide +kernel) 1099 22 (by decide)
    rows1099 rows2402 actual1099 actual2402 refl1099 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1099))

private theorem pair1100 : RangePair 1100 1101 :=
  onePair 1100 (pair_covered ret_all_complete scope ranks1100 linked (by decide +kernel) 1100 22 (by decide)
    rows1100 rows2401 actual1100 actual2401 refl1100 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1100))

private theorem pair1101 : RangePair 1101 1102 :=
  onePair 1101 (pair_covered ret_all_complete scope ranks1101 linked (by decide +kernel) 1101 22 (by decide)
    rows1101 rows2400 actual1101 actual2400 refl1101 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1101))

private theorem pair1102 : RangePair 1102 1103 :=
  onePair 1102 (pair_covered ret_all_complete scope ranks1102 linked (by decide +kernel) 1102 22 (by decide)
    rows1102 rows2399 actual1102 actual2399 refl1102 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1102))

theorem complete : RangePair 1084 1103 := 
  (joinPair (joinPair (joinPair (joinPair pair1084 pair1085) (joinPair pair1086 pair1087)) (joinPair (joinPair pair1088 pair1089) (joinPair pair1090 (joinPair pair1091 pair1092)))) (joinPair (joinPair (joinPair pair1093 pair1094) (joinPair pair1095 (joinPair pair1096 pair1097))) (joinPair (joinPair pair1098 pair1099) (joinPair pair1100 (joinPair pair1101 pair1102)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1084_1103
