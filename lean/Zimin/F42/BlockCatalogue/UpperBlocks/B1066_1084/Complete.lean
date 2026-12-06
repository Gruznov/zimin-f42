import Zimin.F42.BlockCatalogue.UpperBlocks.B1066_1084.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1066_1084
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk18048 {r : LabelGraph.Row} (h : r ∈ r018048) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk18176 {r : LabelGraph.Row} (h : r ∈ r018176) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk18304 {r : LabelGraph.Row} (h : r ∈ r018304) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk37376 {r : LabelGraph.Row} (h : r ∈ r037376) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk37504 {r : LabelGraph.Row} (h : r ∈ r037504) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk37632 {r : LabelGraph.Row} (h : r ∈ r037632) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src1066 : rows1066 = (r018048.drop 16).take 23 := by decide +kernel
theorem actual1066 (r : LabelGraph.Row) (hr : r ∈ rows1066) : r ∈ blockRows := by
  rw [src1066] at hr
  exact chunk18048 (mem_slice rfl hr)

private theorem src1067 : rows1067 = (r018048.drop 39).take 16 := by decide +kernel
theorem actual1067 (r : LabelGraph.Row) (hr : r ∈ rows1067) : r ∈ blockRows := by
  rw [src1067] at hr
  exact chunk18048 (mem_slice rfl hr)

private theorem src1068 : rows1068 = (r018048.drop 55).take 13 := by decide +kernel
theorem actual1068 (r : LabelGraph.Row) (hr : r ∈ rows1068) : r ∈ blockRows := by
  rw [src1068] at hr
  exact chunk18048 (mem_slice rfl hr)

private theorem src1069 : rows1069 = (r018048.drop 68).take 23 := by decide +kernel
theorem actual1069 (r : LabelGraph.Row) (hr : r ∈ rows1069) : r ∈ blockRows := by
  rw [src1069] at hr
  exact chunk18048 (mem_slice rfl hr)

private theorem src1070 : rows1070 = (r018048.drop 91).take 16 := by decide +kernel
theorem actual1070 (r : LabelGraph.Row) (hr : r ∈ rows1070) : r ∈ blockRows := by
  rw [src1070] at hr
  exact chunk18048 (mem_slice rfl hr)

private theorem src1071 : rows1071 = (r018048.drop 107).take 13 := by decide +kernel
theorem actual1071 (r : LabelGraph.Row) (hr : r ∈ rows1071) : r ∈ blockRows := by
  rw [src1071] at hr
  exact chunk18048 (mem_slice rfl hr)

private theorem src1072 : rows1072 = (r018048.drop 120).take 8 ++ (r018176.drop 0).take 15 := by decide +kernel
theorem actual1072 (r : LabelGraph.Row) (hr : r ∈ rows1072) : r ∈ blockRows := by
  rw [src1072] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk18048 (mem_slice rfl h)) (fun h => chunk18176 (mem_slice rfl h))

private theorem src1073 : rows1073 = (r018176.drop 15).take 16 := by decide +kernel
theorem actual1073 (r : LabelGraph.Row) (hr : r ∈ rows1073) : r ∈ blockRows := by
  rw [src1073] at hr
  exact chunk18176 (mem_slice rfl hr)

private theorem src1074 : rows1074 = (r018176.drop 31).take 13 := by decide +kernel
theorem actual1074 (r : LabelGraph.Row) (hr : r ∈ rows1074) : r ∈ blockRows := by
  rw [src1074] at hr
  exact chunk18176 (mem_slice rfl hr)

private theorem src1075 : rows1075 = (r018176.drop 44).take 23 := by decide +kernel
theorem actual1075 (r : LabelGraph.Row) (hr : r ∈ rows1075) : r ∈ blockRows := by
  rw [src1075] at hr
  exact chunk18176 (mem_slice rfl hr)

private theorem src1076 : rows1076 = (r018176.drop 67).take 16 := by decide +kernel
theorem actual1076 (r : LabelGraph.Row) (hr : r ∈ rows1076) : r ∈ blockRows := by
  rw [src1076] at hr
  exact chunk18176 (mem_slice rfl hr)

private theorem src1077 : rows1077 = (r018176.drop 83).take 15 := by decide +kernel
theorem actual1077 (r : LabelGraph.Row) (hr : r ∈ rows1077) : r ∈ blockRows := by
  rw [src1077] at hr
  exact chunk18176 (mem_slice rfl hr)

private theorem src1078 : rows1078 = (r018176.drop 98).take 14 := by decide +kernel
theorem actual1078 (r : LabelGraph.Row) (hr : r ∈ rows1078) : r ∈ blockRows := by
  rw [src1078] at hr
  exact chunk18176 (mem_slice rfl hr)

private theorem src1079 : rows1079 = (r018176.drop 112).take 14 := by decide +kernel
theorem actual1079 (r : LabelGraph.Row) (hr : r ∈ rows1079) : r ∈ blockRows := by
  rw [src1079] at hr
  exact chunk18176 (mem_slice rfl hr)

private theorem src1080 : rows1080 = (r018176.drop 126).take 2 ++ (r018304.drop 0).take 12 := by decide +kernel
theorem actual1080 (r : LabelGraph.Row) (hr : r ∈ rows1080) : r ∈ blockRows := by
  rw [src1080] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk18176 (mem_slice rfl h)) (fun h => chunk18304 (mem_slice rfl h))

private theorem src1081 : rows1081 = (r018304.drop 12).take 14 := by decide +kernel
theorem actual1081 (r : LabelGraph.Row) (hr : r ∈ rows1081) : r ∈ blockRows := by
  rw [src1081] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src1082 : rows1082 = (r018304.drop 26).take 11 := by decide +kernel
theorem actual1082 (r : LabelGraph.Row) (hr : r ∈ rows1082) : r ∈ blockRows := by
  rw [src1082] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src1083 : rows1083 = (r018304.drop 37).take 14 := by decide +kernel
theorem actual1083 (r : LabelGraph.Row) (hr : r ∈ rows1083) : r ∈ blockRows := by
  rw [src1083] at hr
  exact chunk18304 (mem_slice rfl hr)

private theorem src2418 : rows2418 = (r037376.drop 83).take 14 := by decide +kernel
theorem actual2418 (r : LabelGraph.Row) (hr : r ∈ rows2418) : r ∈ blockRows := by
  rw [src2418] at hr
  exact chunk37376 (mem_slice rfl hr)

private theorem src2419 : rows2419 = (r037376.drop 97).take 11 := by decide +kernel
theorem actual2419 (r : LabelGraph.Row) (hr : r ∈ rows2419) : r ∈ blockRows := by
  rw [src2419] at hr
  exact chunk37376 (mem_slice rfl hr)

private theorem src2420 : rows2420 = (r037376.drop 108).take 14 := by decide +kernel
theorem actual2420 (r : LabelGraph.Row) (hr : r ∈ rows2420) : r ∈ blockRows := by
  rw [src2420] at hr
  exact chunk37376 (mem_slice rfl hr)

private theorem src2421 : rows2421 = (r037376.drop 122).take 6 ++ (r037504.drop 0).take 8 := by decide +kernel
theorem actual2421 (r : LabelGraph.Row) (hr : r ∈ rows2421) : r ∈ blockRows := by
  rw [src2421] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk37376 (mem_slice rfl h)) (fun h => chunk37504 (mem_slice rfl h))

private theorem src2422 : rows2422 = (r037504.drop 8).take 14 := by decide +kernel
theorem actual2422 (r : LabelGraph.Row) (hr : r ∈ rows2422) : r ∈ blockRows := by
  rw [src2422] at hr
  exact chunk37504 (mem_slice rfl hr)

private theorem src2423 : rows2423 = (r037504.drop 22).take 14 := by decide +kernel
theorem actual2423 (r : LabelGraph.Row) (hr : r ∈ rows2423) : r ∈ blockRows := by
  rw [src2423] at hr
  exact chunk37504 (mem_slice rfl hr)

private theorem src2424 : rows2424 = (r037504.drop 36).take 15 := by decide +kernel
theorem actual2424 (r : LabelGraph.Row) (hr : r ∈ rows2424) : r ∈ blockRows := by
  rw [src2424] at hr
  exact chunk37504 (mem_slice rfl hr)

private theorem src2425 : rows2425 = (r037504.drop 51).take 16 := by decide +kernel
theorem actual2425 (r : LabelGraph.Row) (hr : r ∈ rows2425) : r ∈ blockRows := by
  rw [src2425] at hr
  exact chunk37504 (mem_slice rfl hr)

private theorem src2426 : rows2426 = (r037504.drop 67).take 23 := by decide +kernel
theorem actual2426 (r : LabelGraph.Row) (hr : r ∈ rows2426) : r ∈ blockRows := by
  rw [src2426] at hr
  exact chunk37504 (mem_slice rfl hr)

private theorem src2427 : rows2427 = (r037504.drop 90).take 13 := by decide +kernel
theorem actual2427 (r : LabelGraph.Row) (hr : r ∈ rows2427) : r ∈ blockRows := by
  rw [src2427] at hr
  exact chunk37504 (mem_slice rfl hr)

private theorem src2428 : rows2428 = (r037504.drop 103).take 16 := by decide +kernel
theorem actual2428 (r : LabelGraph.Row) (hr : r ∈ rows2428) : r ∈ blockRows := by
  rw [src2428] at hr
  exact chunk37504 (mem_slice rfl hr)

private theorem src2429 : rows2429 = (r037504.drop 119).take 9 ++ (r037632.drop 0).take 14 := by decide +kernel
theorem actual2429 (r : LabelGraph.Row) (hr : r ∈ rows2429) : r ∈ blockRows := by
  rw [src2429] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk37504 (mem_slice rfl h)) (fun h => chunk37632 (mem_slice rfl h))

private theorem src2430 : rows2430 = (r037632.drop 14).take 13 := by decide +kernel
theorem actual2430 (r : LabelGraph.Row) (hr : r ∈ rows2430) : r ∈ blockRows := by
  rw [src2430] at hr
  exact chunk37632 (mem_slice rfl hr)

private theorem src2431 : rows2431 = (r037632.drop 27).take 16 := by decide +kernel
theorem actual2431 (r : LabelGraph.Row) (hr : r ∈ rows2431) : r ∈ blockRows := by
  rw [src2431] at hr
  exact chunk37632 (mem_slice rfl hr)

private theorem src2432 : rows2432 = (r037632.drop 43).take 23 := by decide +kernel
theorem actual2432 (r : LabelGraph.Row) (hr : r ∈ rows2432) : r ∈ blockRows := by
  rw [src2432] at hr
  exact chunk37632 (mem_slice rfl hr)

private theorem src2433 : rows2433 = (r037632.drop 66).take 13 := by decide +kernel
theorem actual2433 (r : LabelGraph.Row) (hr : r ∈ rows2433) : r ∈ blockRows := by
  rw [src2433] at hr
  exact chunk37632 (mem_slice rfl hr)

private theorem src2434 : rows2434 = (r037632.drop 79).take 16 := by decide +kernel
theorem actual2434 (r : LabelGraph.Row) (hr : r ∈ rows2434) : r ∈ blockRows := by
  rw [src2434] at hr
  exact chunk37632 (mem_slice rfl hr)

private theorem src2435 : rows2435 = (r037632.drop 95).take 23 := by decide +kernel
theorem actual2435 (r : LabelGraph.Row) (hr : r ∈ rows2435) : r ∈ blockRows := by
  rw [src2435] at hr
  exact chunk37632 (mem_slice rfl hr)

theorem refl1066 : ∀ r ∈ rows1066, ∃ q ∈ rows2435, MirrorRow r q :=
  reflectRow_reached rows1066 rows2435 (by decide +kernel)

theorem refl1067 : ∀ r ∈ rows1067, ∃ q ∈ rows2434, MirrorRow r q :=
  reflectRow_reached rows1067 rows2434 (by decide +kernel)

theorem refl1068 : ∀ r ∈ rows1068, ∃ q ∈ rows2433, MirrorRow r q :=
  reflectRow_reached rows1068 rows2433 (by decide +kernel)

theorem refl1069 : ∀ r ∈ rows1069, ∃ q ∈ rows2432, MirrorRow r q :=
  reflectRow_reached rows1069 rows2432 (by decide +kernel)

theorem refl1070 : ∀ r ∈ rows1070, ∃ q ∈ rows2431, MirrorRow r q :=
  reflectRow_reached rows1070 rows2431 (by decide +kernel)

theorem refl1071 : ∀ r ∈ rows1071, ∃ q ∈ rows2430, MirrorRow r q :=
  reflectRow_reached rows1071 rows2430 (by decide +kernel)

theorem refl1072 : ∀ r ∈ rows1072, ∃ q ∈ rows2429, MirrorRow r q :=
  reflectRow_reached rows1072 rows2429 (by decide +kernel)

theorem refl1073 : ∀ r ∈ rows1073, ∃ q ∈ rows2428, MirrorRow r q :=
  reflectRow_reached rows1073 rows2428 (by decide +kernel)

theorem refl1074 : ∀ r ∈ rows1074, ∃ q ∈ rows2427, MirrorRow r q :=
  reflectRow_reached rows1074 rows2427 (by decide +kernel)

theorem refl1075 : ∀ r ∈ rows1075, ∃ q ∈ rows2426, MirrorRow r q :=
  reflectRow_reached rows1075 rows2426 (by decide +kernel)

theorem refl1076 : ∀ r ∈ rows1076, ∃ q ∈ rows2425, MirrorRow r q :=
  reflectRow_reached rows1076 rows2425 (by decide +kernel)

theorem refl1077 : ∀ r ∈ rows1077, ∃ q ∈ rows2424, MirrorRow r q :=
  reflectRow_reached rows1077 rows2424 (by decide +kernel)

theorem refl1078 : ∀ r ∈ rows1078, ∃ q ∈ rows2423, MirrorRow r q :=
  reflectRow_reached rows1078 rows2423 (by decide +kernel)

theorem refl1079 : ∀ r ∈ rows1079, ∃ q ∈ rows2422, MirrorRow r q :=
  reflectRow_reached rows1079 rows2422 (by decide +kernel)

theorem refl1080 : ∀ r ∈ rows1080, ∃ q ∈ rows2421, MirrorRow r q :=
  reflectRow_reached rows1080 rows2421 (by decide +kernel)

theorem refl1081 : ∀ r ∈ rows1081, ∃ q ∈ rows2420, MirrorRow r q :=
  reflectRow_reached rows1081 rows2420 (by decide +kernel)

theorem refl1082 : ∀ r ∈ rows1082, ∃ q ∈ rows2419, MirrorRow r q :=
  reflectRow_reached rows1082 rows2419 (by decide +kernel)

theorem refl1083 : ∀ r ∈ rows1083, ∃ q ∈ rows2418, MirrorRow r q :=
  reflectRow_reached rows1083 rows2418 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1066 : RangePair 1066 1067 :=
  onePair 1066 (pair_covered ret_all_complete scope ranks1066 linked (by decide +kernel) 1066 22 (by decide)
    rows1066 rows2435 actual1066 actual2435 refl1066 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1066))

private theorem pair1067 : RangePair 1067 1068 :=
  onePair 1067 (pair_covered ret_all_complete scope ranks1067 linked (by decide +kernel) 1067 22 (by decide)
    rows1067 rows2434 actual1067 actual2434 refl1067 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1067))

private theorem pair1068 : RangePair 1068 1069 :=
  onePair 1068 (pair_covered ret_all_complete scope ranks1068 linked (by decide +kernel) 1068 22 (by decide)
    rows1068 rows2433 actual1068 actual2433 refl1068 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1068))

private theorem pair1069 : RangePair 1069 1070 :=
  onePair 1069 (pair_covered ret_all_complete scope ranks1069 linked (by decide +kernel) 1069 22 (by decide)
    rows1069 rows2432 actual1069 actual2432 refl1069 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1069))

private theorem pair1070 : RangePair 1070 1071 :=
  onePair 1070 (pair_covered ret_all_complete scope ranks1070 linked (by decide +kernel) 1070 22 (by decide)
    rows1070 rows2431 actual1070 actual2431 refl1070 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1070))

private theorem pair1071 : RangePair 1071 1072 :=
  onePair 1071 (pair_covered ret_all_complete scope ranks1071 linked (by decide +kernel) 1071 22 (by decide)
    rows1071 rows2430 actual1071 actual2430 refl1071 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1071))

private theorem pair1072 : RangePair 1072 1073 :=
  onePair 1072 (pair_covered ret_all_complete scope ranks1072 linked (by decide +kernel) 1072 22 (by decide)
    rows1072 rows2429 actual1072 actual2429 refl1072 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1072))

private theorem pair1073 : RangePair 1073 1074 :=
  onePair 1073 (pair_covered ret_all_complete scope ranks1073 linked (by decide +kernel) 1073 22 (by decide)
    rows1073 rows2428 actual1073 actual2428 refl1073 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1073))

private theorem pair1074 : RangePair 1074 1075 :=
  onePair 1074 (pair_covered ret_all_complete scope ranks1074 linked (by decide +kernel) 1074 22 (by decide)
    rows1074 rows2427 actual1074 actual2427 refl1074 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1074))

private theorem pair1075 : RangePair 1075 1076 :=
  onePair 1075 (pair_covered ret_all_complete scope ranks1075 linked (by decide +kernel) 1075 22 (by decide)
    rows1075 rows2426 actual1075 actual2426 refl1075 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1075))

private theorem pair1076 : RangePair 1076 1077 :=
  onePair 1076 (pair_covered ret_all_complete scope ranks1076 linked (by decide +kernel) 1076 22 (by decide)
    rows1076 rows2425 actual1076 actual2425 refl1076 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1076))

private theorem pair1077 : RangePair 1077 1078 :=
  onePair 1077 (pair_covered ret_all_complete scope ranks1077 linked (by decide +kernel) 1077 22 (by decide)
    rows1077 rows2424 actual1077 actual2424 refl1077 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1077))

private theorem pair1078 : RangePair 1078 1079 :=
  onePair 1078 (pair_covered ret_all_complete scope ranks1078 linked (by decide +kernel) 1078 22 (by decide)
    rows1078 rows2423 actual1078 actual2423 refl1078 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1078))

private theorem pair1079 : RangePair 1079 1080 :=
  onePair 1079 (pair_covered ret_all_complete scope ranks1079 linked (by decide +kernel) 1079 22 (by decide)
    rows1079 rows2422 actual1079 actual2422 refl1079 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1079))

private theorem pair1080 : RangePair 1080 1081 :=
  onePair 1080 (pair_covered ret_all_complete scope ranks1080 linked (by decide +kernel) 1080 22 (by decide)
    rows1080 rows2421 actual1080 actual2421 refl1080 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1080))

private theorem pair1081 : RangePair 1081 1082 :=
  onePair 1081 (pair_covered ret_all_complete scope ranks1081 linked (by decide +kernel) 1081 22 (by decide)
    rows1081 rows2420 actual1081 actual2420 refl1081 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1081))

private theorem pair1082 : RangePair 1082 1083 :=
  onePair 1082 (pair_covered ret_all_complete scope ranks1082 linked (by decide +kernel) 1082 22 (by decide)
    rows1082 rows2419 actual1082 actual2419 refl1082 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1082))

private theorem pair1083 : RangePair 1083 1084 :=
  onePair 1083 (pair_covered ret_all_complete scope ranks1083 linked (by decide +kernel) 1083 22 (by decide)
    rows1083 rows2418 actual1083 actual2418 refl1083 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1083))

theorem complete : RangePair 1066 1084 := 
  (joinPair (joinPair (joinPair (joinPair pair1066 pair1067) (joinPair pair1068 pair1069)) (joinPair (joinPair pair1070 pair1071) (joinPair pair1072 (joinPair pair1073 pair1074)))) (joinPair (joinPair (joinPair pair1075 pair1076) (joinPair pair1077 pair1078)) (joinPair (joinPair pair1079 pair1080) (joinPair pair1081 (joinPair pair1082 pair1083)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1066_1084
