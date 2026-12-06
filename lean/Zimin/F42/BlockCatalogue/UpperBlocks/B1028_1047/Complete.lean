import Zimin.F42.BlockCatalogue.UpperBlocks.B1028_1047.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1028_1047
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk17408 {r : LabelGraph.Row} (h : r ∈ r017408) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk17536 {r : LabelGraph.Row} (h : r ∈ r017536) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk17664 {r : LabelGraph.Row} (h : r ∈ r017664) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk38016 {r : LabelGraph.Row} (h : r ∈ r038016) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk38144 {r : LabelGraph.Row} (h : r ∈ r038144) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk38272 {r : LabelGraph.Row} (h : r ∈ r038272) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src1028 : rows1028 = (r017408.drop 68).take 23 := by decide +kernel
theorem actual1028 (r : LabelGraph.Row) (hr : r ∈ rows1028) : r ∈ blockRows := by
  rw [src1028] at hr
  exact chunk17408 (mem_slice rfl hr)

private theorem src1029 : rows1029 = (r017408.drop 91).take 16 := by decide +kernel
theorem actual1029 (r : LabelGraph.Row) (hr : r ∈ rows1029) : r ∈ blockRows := by
  rw [src1029] at hr
  exact chunk17408 (mem_slice rfl hr)

private theorem src1030 : rows1030 = (r017408.drop 107).take 13 := by decide +kernel
theorem actual1030 (r : LabelGraph.Row) (hr : r ∈ rows1030) : r ∈ blockRows := by
  rw [src1030] at hr
  exact chunk17408 (mem_slice rfl hr)

private theorem src1031 : rows1031 = (r017408.drop 120).take 8 ++ (r017536.drop 0).take 15 := by decide +kernel
theorem actual1031 (r : LabelGraph.Row) (hr : r ∈ rows1031) : r ∈ blockRows := by
  rw [src1031] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk17408 (mem_slice rfl h)) (fun h => chunk17536 (mem_slice rfl h))

private theorem src1032 : rows1032 = (r017536.drop 15).take 16 := by decide +kernel
theorem actual1032 (r : LabelGraph.Row) (hr : r ∈ rows1032) : r ∈ blockRows := by
  rw [src1032] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1033 : rows1033 = (r017536.drop 31).take 15 := by decide +kernel
theorem actual1033 (r : LabelGraph.Row) (hr : r ∈ rows1033) : r ∈ blockRows := by
  rw [src1033] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1034 : rows1034 = (r017536.drop 46).take 14 := by decide +kernel
theorem actual1034 (r : LabelGraph.Row) (hr : r ∈ rows1034) : r ∈ blockRows := by
  rw [src1034] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1035 : rows1035 = (r017536.drop 60).take 14 := by decide +kernel
theorem actual1035 (r : LabelGraph.Row) (hr : r ∈ rows1035) : r ∈ blockRows := by
  rw [src1035] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1036 : rows1036 = (r017536.drop 74).take 14 := by decide +kernel
theorem actual1036 (r : LabelGraph.Row) (hr : r ∈ rows1036) : r ∈ blockRows := by
  rw [src1036] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1037 : rows1037 = (r017536.drop 88).take 14 := by decide +kernel
theorem actual1037 (r : LabelGraph.Row) (hr : r ∈ rows1037) : r ∈ blockRows := by
  rw [src1037] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1038 : rows1038 = (r017536.drop 102).take 11 := by decide +kernel
theorem actual1038 (r : LabelGraph.Row) (hr : r ∈ rows1038) : r ∈ blockRows := by
  rw [src1038] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1039 : rows1039 = (r017536.drop 113).take 14 := by decide +kernel
theorem actual1039 (r : LabelGraph.Row) (hr : r ∈ rows1039) : r ∈ blockRows := by
  rw [src1039] at hr
  exact chunk17536 (mem_slice rfl hr)

private theorem src1040 : rows1040 = (r017536.drop 127).take 1 ++ (r017664.drop 0).take 13 := by decide +kernel
theorem actual1040 (r : LabelGraph.Row) (hr : r ∈ rows1040) : r ∈ blockRows := by
  rw [src1040] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk17536 (mem_slice rfl h)) (fun h => chunk17664 (mem_slice rfl h))

private theorem src1041 : rows1041 = (r017664.drop 13).take 14 := by decide +kernel
theorem actual1041 (r : LabelGraph.Row) (hr : r ∈ rows1041) : r ∈ blockRows := by
  rw [src1041] at hr
  exact chunk17664 (mem_slice rfl hr)

private theorem src1042 : rows1042 = (r017664.drop 27).take 14 := by decide +kernel
theorem actual1042 (r : LabelGraph.Row) (hr : r ∈ rows1042) : r ∈ blockRows := by
  rw [src1042] at hr
  exact chunk17664 (mem_slice rfl hr)

private theorem src1043 : rows1043 = (r017664.drop 41).take 13 := by decide +kernel
theorem actual1043 (r : LabelGraph.Row) (hr : r ∈ rows1043) : r ∈ blockRows := by
  rw [src1043] at hr
  exact chunk17664 (mem_slice rfl hr)

private theorem src1044 : rows1044 = (r017664.drop 54).take 23 := by decide +kernel
theorem actual1044 (r : LabelGraph.Row) (hr : r ∈ rows1044) : r ∈ blockRows := by
  rw [src1044] at hr
  exact chunk17664 (mem_slice rfl hr)

private theorem src1045 : rows1045 = (r017664.drop 77).take 16 := by decide +kernel
theorem actual1045 (r : LabelGraph.Row) (hr : r ∈ rows1045) : r ∈ blockRows := by
  rw [src1045] at hr
  exact chunk17664 (mem_slice rfl hr)

private theorem src1046 : rows1046 = (r017664.drop 93).take 13 := by decide +kernel
theorem actual1046 (r : LabelGraph.Row) (hr : r ∈ rows1046) : r ∈ blockRows := by
  rw [src1046] at hr
  exact chunk17664 (mem_slice rfl hr)

private theorem src2455 : rows2455 = (r038016.drop 28).take 13 := by decide +kernel
theorem actual2455 (r : LabelGraph.Row) (hr : r ∈ rows2455) : r ∈ blockRows := by
  rw [src2455] at hr
  exact chunk38016 (mem_slice rfl hr)

private theorem src2456 : rows2456 = (r038016.drop 41).take 16 := by decide +kernel
theorem actual2456 (r : LabelGraph.Row) (hr : r ∈ rows2456) : r ∈ blockRows := by
  rw [src2456] at hr
  exact chunk38016 (mem_slice rfl hr)

private theorem src2457 : rows2457 = (r038016.drop 57).take 23 := by decide +kernel
theorem actual2457 (r : LabelGraph.Row) (hr : r ∈ rows2457) : r ∈ blockRows := by
  rw [src2457] at hr
  exact chunk38016 (mem_slice rfl hr)

private theorem src2458 : rows2458 = (r038016.drop 80).take 13 := by decide +kernel
theorem actual2458 (r : LabelGraph.Row) (hr : r ∈ rows2458) : r ∈ blockRows := by
  rw [src2458] at hr
  exact chunk38016 (mem_slice rfl hr)

private theorem src2459 : rows2459 = (r038016.drop 93).take 14 := by decide +kernel
theorem actual2459 (r : LabelGraph.Row) (hr : r ∈ rows2459) : r ∈ blockRows := by
  rw [src2459] at hr
  exact chunk38016 (mem_slice rfl hr)

private theorem src2460 : rows2460 = (r038016.drop 107).take 14 := by decide +kernel
theorem actual2460 (r : LabelGraph.Row) (hr : r ∈ rows2460) : r ∈ blockRows := by
  rw [src2460] at hr
  exact chunk38016 (mem_slice rfl hr)

private theorem src2461 : rows2461 = (r038016.drop 121).take 7 ++ (r038144.drop 0).take 7 := by decide +kernel
theorem actual2461 (r : LabelGraph.Row) (hr : r ∈ rows2461) : r ∈ blockRows := by
  rw [src2461] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38016 (mem_slice rfl h)) (fun h => chunk38144 (mem_slice rfl h))

private theorem src2462 : rows2462 = (r038144.drop 7).take 14 := by decide +kernel
theorem actual2462 (r : LabelGraph.Row) (hr : r ∈ rows2462) : r ∈ blockRows := by
  rw [src2462] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2463 : rows2463 = (r038144.drop 21).take 11 := by decide +kernel
theorem actual2463 (r : LabelGraph.Row) (hr : r ∈ rows2463) : r ∈ blockRows := by
  rw [src2463] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2464 : rows2464 = (r038144.drop 32).take 14 := by decide +kernel
theorem actual2464 (r : LabelGraph.Row) (hr : r ∈ rows2464) : r ∈ blockRows := by
  rw [src2464] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2465 : rows2465 = (r038144.drop 46).take 14 := by decide +kernel
theorem actual2465 (r : LabelGraph.Row) (hr : r ∈ rows2465) : r ∈ blockRows := by
  rw [src2465] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2466 : rows2466 = (r038144.drop 60).take 14 := by decide +kernel
theorem actual2466 (r : LabelGraph.Row) (hr : r ∈ rows2466) : r ∈ blockRows := by
  rw [src2466] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2467 : rows2467 = (r038144.drop 74).take 14 := by decide +kernel
theorem actual2467 (r : LabelGraph.Row) (hr : r ∈ rows2467) : r ∈ blockRows := by
  rw [src2467] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2468 : rows2468 = (r038144.drop 88).take 15 := by decide +kernel
theorem actual2468 (r : LabelGraph.Row) (hr : r ∈ rows2468) : r ∈ blockRows := by
  rw [src2468] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2469 : rows2469 = (r038144.drop 103).take 16 := by decide +kernel
theorem actual2469 (r : LabelGraph.Row) (hr : r ∈ rows2469) : r ∈ blockRows := by
  rw [src2469] at hr
  exact chunk38144 (mem_slice rfl hr)

private theorem src2470 : rows2470 = (r038144.drop 119).take 9 ++ (r038272.drop 0).take 14 := by decide +kernel
theorem actual2470 (r : LabelGraph.Row) (hr : r ∈ rows2470) : r ∈ blockRows := by
  rw [src2470] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38144 (mem_slice rfl h)) (fun h => chunk38272 (mem_slice rfl h))

private theorem src2471 : rows2471 = (r038272.drop 14).take 13 := by decide +kernel
theorem actual2471 (r : LabelGraph.Row) (hr : r ∈ rows2471) : r ∈ blockRows := by
  rw [src2471] at hr
  exact chunk38272 (mem_slice rfl hr)

private theorem src2472 : rows2472 = (r038272.drop 27).take 16 := by decide +kernel
theorem actual2472 (r : LabelGraph.Row) (hr : r ∈ rows2472) : r ∈ blockRows := by
  rw [src2472] at hr
  exact chunk38272 (mem_slice rfl hr)

private theorem src2473 : rows2473 = (r038272.drop 43).take 23 := by decide +kernel
theorem actual2473 (r : LabelGraph.Row) (hr : r ∈ rows2473) : r ∈ blockRows := by
  rw [src2473] at hr
  exact chunk38272 (mem_slice rfl hr)

theorem refl1028 : ∀ r ∈ rows1028, ∃ q ∈ rows2473, MirrorRow r q :=
  reflectRow_reached rows1028 rows2473 (by decide +kernel)

theorem refl1029 : ∀ r ∈ rows1029, ∃ q ∈ rows2472, MirrorRow r q :=
  reflectRow_reached rows1029 rows2472 (by decide +kernel)

theorem refl1030 : ∀ r ∈ rows1030, ∃ q ∈ rows2471, MirrorRow r q :=
  reflectRow_reached rows1030 rows2471 (by decide +kernel)

theorem refl1031 : ∀ r ∈ rows1031, ∃ q ∈ rows2470, MirrorRow r q :=
  reflectRow_reached rows1031 rows2470 (by decide +kernel)

theorem refl1032 : ∀ r ∈ rows1032, ∃ q ∈ rows2469, MirrorRow r q :=
  reflectRow_reached rows1032 rows2469 (by decide +kernel)

theorem refl1033 : ∀ r ∈ rows1033, ∃ q ∈ rows2468, MirrorRow r q :=
  reflectRow_reached rows1033 rows2468 (by decide +kernel)

theorem refl1034 : ∀ r ∈ rows1034, ∃ q ∈ rows2467, MirrorRow r q :=
  reflectRow_reached rows1034 rows2467 (by decide +kernel)

theorem refl1035 : ∀ r ∈ rows1035, ∃ q ∈ rows2466, MirrorRow r q :=
  reflectRow_reached rows1035 rows2466 (by decide +kernel)

theorem refl1036 : ∀ r ∈ rows1036, ∃ q ∈ rows2465, MirrorRow r q :=
  reflectRow_reached rows1036 rows2465 (by decide +kernel)

theorem refl1037 : ∀ r ∈ rows1037, ∃ q ∈ rows2464, MirrorRow r q :=
  reflectRow_reached rows1037 rows2464 (by decide +kernel)

theorem refl1038 : ∀ r ∈ rows1038, ∃ q ∈ rows2463, MirrorRow r q :=
  reflectRow_reached rows1038 rows2463 (by decide +kernel)

theorem refl1039 : ∀ r ∈ rows1039, ∃ q ∈ rows2462, MirrorRow r q :=
  reflectRow_reached rows1039 rows2462 (by decide +kernel)

theorem refl1040 : ∀ r ∈ rows1040, ∃ q ∈ rows2461, MirrorRow r q :=
  reflectRow_reached rows1040 rows2461 (by decide +kernel)

theorem refl1041 : ∀ r ∈ rows1041, ∃ q ∈ rows2460, MirrorRow r q :=
  reflectRow_reached rows1041 rows2460 (by decide +kernel)

theorem refl1042 : ∀ r ∈ rows1042, ∃ q ∈ rows2459, MirrorRow r q :=
  reflectRow_reached rows1042 rows2459 (by decide +kernel)

theorem refl1043 : ∀ r ∈ rows1043, ∃ q ∈ rows2458, MirrorRow r q :=
  reflectRow_reached rows1043 rows2458 (by decide +kernel)

theorem refl1044 : ∀ r ∈ rows1044, ∃ q ∈ rows2457, MirrorRow r q :=
  reflectRow_reached rows1044 rows2457 (by decide +kernel)

theorem refl1045 : ∀ r ∈ rows1045, ∃ q ∈ rows2456, MirrorRow r q :=
  reflectRow_reached rows1045 rows2456 (by decide +kernel)

theorem refl1046 : ∀ r ∈ rows1046, ∃ q ∈ rows2455, MirrorRow r q :=
  reflectRow_reached rows1046 rows2455 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1028 : RangePair 1028 1029 :=
  onePair 1028 (pair_covered ret_all_complete scope ranks1028 linked (by decide +kernel) 1028 22 (by decide)
    rows1028 rows2473 actual1028 actual2473 refl1028 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1028))

private theorem pair1029 : RangePair 1029 1030 :=
  onePair 1029 (pair_covered ret_all_complete scope ranks1029 linked (by decide +kernel) 1029 22 (by decide)
    rows1029 rows2472 actual1029 actual2472 refl1029 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1029))

private theorem pair1030 : RangePair 1030 1031 :=
  onePair 1030 (pair_covered ret_all_complete scope ranks1030 linked (by decide +kernel) 1030 22 (by decide)
    rows1030 rows2471 actual1030 actual2471 refl1030 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1030))

private theorem pair1031 : RangePair 1031 1032 :=
  onePair 1031 (pair_covered ret_all_complete scope ranks1031 linked (by decide +kernel) 1031 22 (by decide)
    rows1031 rows2470 actual1031 actual2470 refl1031 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1031))

private theorem pair1032 : RangePair 1032 1033 :=
  onePair 1032 (pair_covered ret_all_complete scope ranks1032 linked (by decide +kernel) 1032 22 (by decide)
    rows1032 rows2469 actual1032 actual2469 refl1032 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1032))

private theorem pair1033 : RangePair 1033 1034 :=
  onePair 1033 (pair_covered ret_all_complete scope ranks1033 linked (by decide +kernel) 1033 22 (by decide)
    rows1033 rows2468 actual1033 actual2468 refl1033 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1033))

private theorem pair1034 : RangePair 1034 1035 :=
  onePair 1034 (pair_covered ret_all_complete scope ranks1034 linked (by decide +kernel) 1034 22 (by decide)
    rows1034 rows2467 actual1034 actual2467 refl1034 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1034))

private theorem pair1035 : RangePair 1035 1036 :=
  onePair 1035 (pair_covered ret_all_complete scope ranks1035 linked (by decide +kernel) 1035 22 (by decide)
    rows1035 rows2466 actual1035 actual2466 refl1035 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1035))

private theorem pair1036 : RangePair 1036 1037 :=
  onePair 1036 (pair_covered ret_all_complete scope ranks1036 linked (by decide +kernel) 1036 22 (by decide)
    rows1036 rows2465 actual1036 actual2465 refl1036 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1036))

private theorem pair1037 : RangePair 1037 1038 :=
  onePair 1037 (pair_covered ret_all_complete scope ranks1037 linked (by decide +kernel) 1037 22 (by decide)
    rows1037 rows2464 actual1037 actual2464 refl1037 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1037))

private theorem pair1038 : RangePair 1038 1039 :=
  onePair 1038 (pair_covered ret_all_complete scope ranks1038 linked (by decide +kernel) 1038 22 (by decide)
    rows1038 rows2463 actual1038 actual2463 refl1038 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1038))

private theorem pair1039 : RangePair 1039 1040 :=
  onePair 1039 (pair_covered ret_all_complete scope ranks1039 linked (by decide +kernel) 1039 22 (by decide)
    rows1039 rows2462 actual1039 actual2462 refl1039 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1039))

private theorem pair1040 : RangePair 1040 1041 :=
  onePair 1040 (pair_covered ret_all_complete scope ranks1040 linked (by decide +kernel) 1040 22 (by decide)
    rows1040 rows2461 actual1040 actual2461 refl1040 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1040))

private theorem pair1041 : RangePair 1041 1042 :=
  onePair 1041 (pair_covered ret_all_complete scope ranks1041 linked (by decide +kernel) 1041 22 (by decide)
    rows1041 rows2460 actual1041 actual2460 refl1041 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1041))

private theorem pair1042 : RangePair 1042 1043 :=
  onePair 1042 (pair_covered ret_all_complete scope ranks1042 linked (by decide +kernel) 1042 22 (by decide)
    rows1042 rows2459 actual1042 actual2459 refl1042 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1042))

private theorem pair1043 : RangePair 1043 1044 :=
  onePair 1043 (pair_covered ret_all_complete scope ranks1043 linked (by decide +kernel) 1043 22 (by decide)
    rows1043 rows2458 actual1043 actual2458 refl1043 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1043))

private theorem pair1044 : RangePair 1044 1045 :=
  onePair 1044 (pair_covered ret_all_complete scope ranks1044 linked (by decide +kernel) 1044 22 (by decide)
    rows1044 rows2457 actual1044 actual2457 refl1044 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1044))

private theorem pair1045 : RangePair 1045 1046 :=
  onePair 1045 (pair_covered ret_all_complete scope ranks1045 linked (by decide +kernel) 1045 22 (by decide)
    rows1045 rows2456 actual1045 actual2456 refl1045 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1045))

private theorem pair1046 : RangePair 1046 1047 :=
  onePair 1046 (pair_covered ret_all_complete scope ranks1046 linked (by decide +kernel) 1046 22 (by decide)
    rows1046 rows2455 actual1046 actual2455 refl1046 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1046))

theorem complete : RangePair 1028 1047 := 
  (joinPair (joinPair (joinPair (joinPair pair1028 pair1029) (joinPair pair1030 pair1031)) (joinPair (joinPair pair1032 pair1033) (joinPair pair1034 (joinPair pair1035 pair1036)))) (joinPair (joinPair (joinPair pair1037 pair1038) (joinPair pair1039 (joinPair pair1040 pair1041))) (joinPair (joinPair pair1042 pair1043) (joinPair pair1044 (joinPair pair1045 pair1046)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1028_1047
