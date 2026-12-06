import Zimin.F42.BlockCatalogue.UpperBlocks.B1009_1028.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B1009_1028
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk17152 {r : LabelGraph.Row} (h : r ∈ r017152) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk17280 {r : LabelGraph.Row} (h : r ∈ r017280) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk17408 {r : LabelGraph.Row} (h : r ∈ r017408) : r ∈ blockRows := by
  have hs : r ∈ seg016384 := by
    simp only [seg016384, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))

private theorem chunk38272 {r : LabelGraph.Row} (h : r ∈ r038272) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk38400 {r : LabelGraph.Row} (h : r ∈ r038400) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk38528 {r : LabelGraph.Row} (h : r ∈ r038528) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src1009 : rows1009 = (r017152.drop 30).take 23 := by decide +kernel
theorem actual1009 (r : LabelGraph.Row) (hr : r ∈ rows1009) : r ∈ blockRows := by
  rw [src1009] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src1010 : rows1010 = (r017152.drop 53).take 16 := by decide +kernel
theorem actual1010 (r : LabelGraph.Row) (hr : r ∈ rows1010) : r ∈ blockRows := by
  rw [src1010] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src1011 : rows1011 = (r017152.drop 69).take 15 := by decide +kernel
theorem actual1011 (r : LabelGraph.Row) (hr : r ∈ rows1011) : r ∈ blockRows := by
  rw [src1011] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src1012 : rows1012 = (r017152.drop 84).take 14 := by decide +kernel
theorem actual1012 (r : LabelGraph.Row) (hr : r ∈ rows1012) : r ∈ blockRows := by
  rw [src1012] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src1013 : rows1013 = (r017152.drop 98).take 14 := by decide +kernel
theorem actual1013 (r : LabelGraph.Row) (hr : r ∈ rows1013) : r ∈ blockRows := by
  rw [src1013] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src1014 : rows1014 = (r017152.drop 112).take 14 := by decide +kernel
theorem actual1014 (r : LabelGraph.Row) (hr : r ∈ rows1014) : r ∈ blockRows := by
  rw [src1014] at hr
  exact chunk17152 (mem_slice rfl hr)

private theorem src1015 : rows1015 = (r017152.drop 126).take 2 ++ (r017280.drop 0).take 12 := by decide +kernel
theorem actual1015 (r : LabelGraph.Row) (hr : r ∈ rows1015) : r ∈ blockRows := by
  rw [src1015] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk17152 (mem_slice rfl h)) (fun h => chunk17280 (mem_slice rfl h))

private theorem src1016 : rows1016 = (r017280.drop 12).take 11 := by decide +kernel
theorem actual1016 (r : LabelGraph.Row) (hr : r ∈ rows1016) : r ∈ blockRows := by
  rw [src1016] at hr
  exact chunk17280 (mem_slice rfl hr)

private theorem src1017 : rows1017 = (r017280.drop 23).take 14 := by decide +kernel
theorem actual1017 (r : LabelGraph.Row) (hr : r ∈ rows1017) : r ∈ blockRows := by
  rw [src1017] at hr
  exact chunk17280 (mem_slice rfl hr)

private theorem src1018 : rows1018 = (r017280.drop 37).take 14 := by decide +kernel
theorem actual1018 (r : LabelGraph.Row) (hr : r ∈ rows1018) : r ∈ blockRows := by
  rw [src1018] at hr
  exact chunk17280 (mem_slice rfl hr)

private theorem src1019 : rows1019 = (r017280.drop 51).take 14 := by decide +kernel
theorem actual1019 (r : LabelGraph.Row) (hr : r ∈ rows1019) : r ∈ blockRows := by
  rw [src1019] at hr
  exact chunk17280 (mem_slice rfl hr)

private theorem src1020 : rows1020 = (r017280.drop 65).take 14 := by decide +kernel
theorem actual1020 (r : LabelGraph.Row) (hr : r ∈ rows1020) : r ∈ blockRows := by
  rw [src1020] at hr
  exact chunk17280 (mem_slice rfl hr)

private theorem src1021 : rows1021 = (r017280.drop 79).take 13 := by decide +kernel
theorem actual1021 (r : LabelGraph.Row) (hr : r ∈ rows1021) : r ∈ blockRows := by
  rw [src1021] at hr
  exact chunk17280 (mem_slice rfl hr)

private theorem src1022 : rows1022 = (r017280.drop 92).take 23 := by decide +kernel
theorem actual1022 (r : LabelGraph.Row) (hr : r ∈ rows1022) : r ∈ blockRows := by
  rw [src1022] at hr
  exact chunk17280 (mem_slice rfl hr)

private theorem src1023 : rows1023 = (r017280.drop 115).take 13 ++ (r017408.drop 0).take 3 := by decide +kernel
theorem actual1023 (r : LabelGraph.Row) (hr : r ∈ rows1023) : r ∈ blockRows := by
  rw [src1023] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk17280 (mem_slice rfl h)) (fun h => chunk17408 (mem_slice rfl h))

private theorem src1024 : rows1024 = (r017408.drop 3).take 13 := by decide +kernel
theorem actual1024 (r : LabelGraph.Row) (hr : r ∈ rows1024) : r ∈ blockRows := by
  rw [src1024] at hr
  exact chunk17408 (mem_slice rfl hr)

private theorem src1025 : rows1025 = (r017408.drop 16).take 23 := by decide +kernel
theorem actual1025 (r : LabelGraph.Row) (hr : r ∈ rows1025) : r ∈ blockRows := by
  rw [src1025] at hr
  exact chunk17408 (mem_slice rfl hr)

private theorem src1026 : rows1026 = (r017408.drop 39).take 16 := by decide +kernel
theorem actual1026 (r : LabelGraph.Row) (hr : r ∈ rows1026) : r ∈ blockRows := by
  rw [src1026] at hr
  exact chunk17408 (mem_slice rfl hr)

private theorem src1027 : rows1027 = (r017408.drop 55).take 13 := by decide +kernel
theorem actual1027 (r : LabelGraph.Row) (hr : r ∈ rows1027) : r ∈ blockRows := by
  rw [src1027] at hr
  exact chunk17408 (mem_slice rfl hr)

private theorem src2474 : rows2474 = (r038272.drop 66).take 13 := by decide +kernel
theorem actual2474 (r : LabelGraph.Row) (hr : r ∈ rows2474) : r ∈ blockRows := by
  rw [src2474] at hr
  exact chunk38272 (mem_slice rfl hr)

private theorem src2475 : rows2475 = (r038272.drop 79).take 16 := by decide +kernel
theorem actual2475 (r : LabelGraph.Row) (hr : r ∈ rows2475) : r ∈ blockRows := by
  rw [src2475] at hr
  exact chunk38272 (mem_slice rfl hr)

private theorem src2476 : rows2476 = (r038272.drop 95).take 23 := by decide +kernel
theorem actual2476 (r : LabelGraph.Row) (hr : r ∈ rows2476) : r ∈ blockRows := by
  rw [src2476] at hr
  exact chunk38272 (mem_slice rfl hr)

private theorem src2477 : rows2477 = (r038272.drop 118).take 10 ++ (r038400.drop 0).take 3 := by decide +kernel
theorem actual2477 (r : LabelGraph.Row) (hr : r ∈ rows2477) : r ∈ blockRows := by
  rw [src2477] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38272 (mem_slice rfl h)) (fun h => chunk38400 (mem_slice rfl h))

private theorem src2478 : rows2478 = (r038400.drop 3).take 16 := by decide +kernel
theorem actual2478 (r : LabelGraph.Row) (hr : r ∈ rows2478) : r ∈ blockRows := by
  rw [src2478] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2479 : rows2479 = (r038400.drop 19).take 23 := by decide +kernel
theorem actual2479 (r : LabelGraph.Row) (hr : r ∈ rows2479) : r ∈ blockRows := by
  rw [src2479] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2480 : rows2480 = (r038400.drop 42).take 13 := by decide +kernel
theorem actual2480 (r : LabelGraph.Row) (hr : r ∈ rows2480) : r ∈ blockRows := by
  rw [src2480] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2481 : rows2481 = (r038400.drop 55).take 14 := by decide +kernel
theorem actual2481 (r : LabelGraph.Row) (hr : r ∈ rows2481) : r ∈ blockRows := by
  rw [src2481] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2482 : rows2482 = (r038400.drop 69).take 14 := by decide +kernel
theorem actual2482 (r : LabelGraph.Row) (hr : r ∈ rows2482) : r ∈ blockRows := by
  rw [src2482] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2483 : rows2483 = (r038400.drop 83).take 14 := by decide +kernel
theorem actual2483 (r : LabelGraph.Row) (hr : r ∈ rows2483) : r ∈ blockRows := by
  rw [src2483] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2484 : rows2484 = (r038400.drop 97).take 14 := by decide +kernel
theorem actual2484 (r : LabelGraph.Row) (hr : r ∈ rows2484) : r ∈ blockRows := by
  rw [src2484] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2485 : rows2485 = (r038400.drop 111).take 11 := by decide +kernel
theorem actual2485 (r : LabelGraph.Row) (hr : r ∈ rows2485) : r ∈ blockRows := by
  rw [src2485] at hr
  exact chunk38400 (mem_slice rfl hr)

private theorem src2486 : rows2486 = (r038400.drop 122).take 6 ++ (r038528.drop 0).take 8 := by decide +kernel
theorem actual2486 (r : LabelGraph.Row) (hr : r ∈ rows2486) : r ∈ blockRows := by
  rw [src2486] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk38400 (mem_slice rfl h)) (fun h => chunk38528 (mem_slice rfl h))

private theorem src2487 : rows2487 = (r038528.drop 8).take 14 := by decide +kernel
theorem actual2487 (r : LabelGraph.Row) (hr : r ∈ rows2487) : r ∈ blockRows := by
  rw [src2487] at hr
  exact chunk38528 (mem_slice rfl hr)

private theorem src2488 : rows2488 = (r038528.drop 22).take 14 := by decide +kernel
theorem actual2488 (r : LabelGraph.Row) (hr : r ∈ rows2488) : r ∈ blockRows := by
  rw [src2488] at hr
  exact chunk38528 (mem_slice rfl hr)

private theorem src2489 : rows2489 = (r038528.drop 36).take 14 := by decide +kernel
theorem actual2489 (r : LabelGraph.Row) (hr : r ∈ rows2489) : r ∈ blockRows := by
  rw [src2489] at hr
  exact chunk38528 (mem_slice rfl hr)

private theorem src2490 : rows2490 = (r038528.drop 50).take 15 := by decide +kernel
theorem actual2490 (r : LabelGraph.Row) (hr : r ∈ rows2490) : r ∈ blockRows := by
  rw [src2490] at hr
  exact chunk38528 (mem_slice rfl hr)

private theorem src2491 : rows2491 = (r038528.drop 65).take 16 := by decide +kernel
theorem actual2491 (r : LabelGraph.Row) (hr : r ∈ rows2491) : r ∈ blockRows := by
  rw [src2491] at hr
  exact chunk38528 (mem_slice rfl hr)

private theorem src2492 : rows2492 = (r038528.drop 81).take 23 := by decide +kernel
theorem actual2492 (r : LabelGraph.Row) (hr : r ∈ rows2492) : r ∈ blockRows := by
  rw [src2492] at hr
  exact chunk38528 (mem_slice rfl hr)

theorem refl1009 : ∀ r ∈ rows1009, ∃ q ∈ rows2492, MirrorRow r q :=
  reflectRow_reached rows1009 rows2492 (by decide +kernel)

theorem refl1010 : ∀ r ∈ rows1010, ∃ q ∈ rows2491, MirrorRow r q :=
  reflectRow_reached rows1010 rows2491 (by decide +kernel)

theorem refl1011 : ∀ r ∈ rows1011, ∃ q ∈ rows2490, MirrorRow r q :=
  reflectRow_reached rows1011 rows2490 (by decide +kernel)

theorem refl1012 : ∀ r ∈ rows1012, ∃ q ∈ rows2489, MirrorRow r q :=
  reflectRow_reached rows1012 rows2489 (by decide +kernel)

theorem refl1013 : ∀ r ∈ rows1013, ∃ q ∈ rows2488, MirrorRow r q :=
  reflectRow_reached rows1013 rows2488 (by decide +kernel)

theorem refl1014 : ∀ r ∈ rows1014, ∃ q ∈ rows2487, MirrorRow r q :=
  reflectRow_reached rows1014 rows2487 (by decide +kernel)

theorem refl1015 : ∀ r ∈ rows1015, ∃ q ∈ rows2486, MirrorRow r q :=
  reflectRow_reached rows1015 rows2486 (by decide +kernel)

theorem refl1016 : ∀ r ∈ rows1016, ∃ q ∈ rows2485, MirrorRow r q :=
  reflectRow_reached rows1016 rows2485 (by decide +kernel)

theorem refl1017 : ∀ r ∈ rows1017, ∃ q ∈ rows2484, MirrorRow r q :=
  reflectRow_reached rows1017 rows2484 (by decide +kernel)

theorem refl1018 : ∀ r ∈ rows1018, ∃ q ∈ rows2483, MirrorRow r q :=
  reflectRow_reached rows1018 rows2483 (by decide +kernel)

theorem refl1019 : ∀ r ∈ rows1019, ∃ q ∈ rows2482, MirrorRow r q :=
  reflectRow_reached rows1019 rows2482 (by decide +kernel)

theorem refl1020 : ∀ r ∈ rows1020, ∃ q ∈ rows2481, MirrorRow r q :=
  reflectRow_reached rows1020 rows2481 (by decide +kernel)

theorem refl1021 : ∀ r ∈ rows1021, ∃ q ∈ rows2480, MirrorRow r q :=
  reflectRow_reached rows1021 rows2480 (by decide +kernel)

theorem refl1022 : ∀ r ∈ rows1022, ∃ q ∈ rows2479, MirrorRow r q :=
  reflectRow_reached rows1022 rows2479 (by decide +kernel)

theorem refl1023 : ∀ r ∈ rows1023, ∃ q ∈ rows2478, MirrorRow r q :=
  reflectRow_reached rows1023 rows2478 (by decide +kernel)

theorem refl1024 : ∀ r ∈ rows1024, ∃ q ∈ rows2477, MirrorRow r q :=
  reflectRow_reached rows1024 rows2477 (by decide +kernel)

theorem refl1025 : ∀ r ∈ rows1025, ∃ q ∈ rows2476, MirrorRow r q :=
  reflectRow_reached rows1025 rows2476 (by decide +kernel)

theorem refl1026 : ∀ r ∈ rows1026, ∃ q ∈ rows2475, MirrorRow r q :=
  reflectRow_reached rows1026 rows2475 (by decide +kernel)

theorem refl1027 : ∀ r ∈ rows1027, ∃ q ∈ rows2474, MirrorRow r q :=
  reflectRow_reached rows1027 rows2474 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair1009 : RangePair 1009 1010 :=
  onePair 1009 (pair_covered ret_all_complete scope ranks1009 linked (by decide +kernel) 1009 22 (by decide)
    rows1009 rows2492 actual1009 actual2492 refl1009 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1009))

private theorem pair1010 : RangePair 1010 1011 :=
  onePair 1010 (pair_covered ret_all_complete scope ranks1010 linked (by decide +kernel) 1010 22 (by decide)
    rows1010 rows2491 actual1010 actual2491 refl1010 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1010))

private theorem pair1011 : RangePair 1011 1012 :=
  onePair 1011 (pair_covered ret_all_complete scope ranks1011 linked (by decide +kernel) 1011 22 (by decide)
    rows1011 rows2490 actual1011 actual2490 refl1011 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1011))

private theorem pair1012 : RangePair 1012 1013 :=
  onePair 1012 (pair_covered ret_all_complete scope ranks1012 linked (by decide +kernel) 1012 22 (by decide)
    rows1012 rows2489 actual1012 actual2489 refl1012 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1012))

private theorem pair1013 : RangePair 1013 1014 :=
  onePair 1013 (pair_covered ret_all_complete scope ranks1013 linked (by decide +kernel) 1013 22 (by decide)
    rows1013 rows2488 actual1013 actual2488 refl1013 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1013))

private theorem pair1014 : RangePair 1014 1015 :=
  onePair 1014 (pair_covered ret_all_complete scope ranks1014 linked (by decide +kernel) 1014 22 (by decide)
    rows1014 rows2487 actual1014 actual2487 refl1014 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1014))

private theorem pair1015 : RangePair 1015 1016 :=
  onePair 1015 (pair_covered ret_all_complete scope ranks1015 linked (by decide +kernel) 1015 22 (by decide)
    rows1015 rows2486 actual1015 actual2486 refl1015 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1015))

private theorem pair1016 : RangePair 1016 1017 :=
  onePair 1016 (pair_covered ret_all_complete scope ranks1016 linked (by decide +kernel) 1016 22 (by decide)
    rows1016 rows2485 actual1016 actual2485 refl1016 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1016))

private theorem pair1017 : RangePair 1017 1018 :=
  onePair 1017 (pair_covered ret_all_complete scope ranks1017 linked (by decide +kernel) 1017 22 (by decide)
    rows1017 rows2484 actual1017 actual2484 refl1017 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1017))

private theorem pair1018 : RangePair 1018 1019 :=
  onePair 1018 (pair_covered ret_all_complete scope ranks1018 linked (by decide +kernel) 1018 22 (by decide)
    rows1018 rows2483 actual1018 actual2483 refl1018 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1018))

private theorem pair1019 : RangePair 1019 1020 :=
  onePair 1019 (pair_covered ret_all_complete scope ranks1019 linked (by decide +kernel) 1019 22 (by decide)
    rows1019 rows2482 actual1019 actual2482 refl1019 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1019))

private theorem pair1020 : RangePair 1020 1021 :=
  onePair 1020 (pair_covered ret_all_complete scope ranks1020 linked (by decide +kernel) 1020 22 (by decide)
    rows1020 rows2481 actual1020 actual2481 refl1020 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1020))

private theorem pair1021 : RangePair 1021 1022 :=
  onePair 1021 (pair_covered ret_all_complete scope ranks1021 linked (by decide +kernel) 1021 22 (by decide)
    rows1021 rows2480 actual1021 actual2480 refl1021 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1021))

private theorem pair1022 : RangePair 1022 1023 :=
  onePair 1022 (pair_covered ret_all_complete scope ranks1022 linked (by decide +kernel) 1022 22 (by decide)
    rows1022 rows2479 actual1022 actual2479 refl1022 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1022))

private theorem pair1023 : RangePair 1023 1024 :=
  onePair 1023 (pair_covered ret_all_complete scope ranks1023 linked (by decide +kernel) 1023 22 (by decide)
    rows1023 rows2478 actual1023 actual2478 refl1023 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1023))

private theorem pair1024 : RangePair 1024 1025 :=
  onePair 1024 (pair_covered ret_all_complete scope ranks1024 linked (by decide +kernel) 1024 22 (by decide)
    rows1024 rows2477 actual1024 actual2477 refl1024 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1024))

private theorem pair1025 : RangePair 1025 1026 :=
  onePair 1025 (pair_covered ret_all_complete scope ranks1025 linked (by decide +kernel) 1025 22 (by decide)
    rows1025 rows2476 actual1025 actual2476 refl1025 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1025))

private theorem pair1026 : RangePair 1026 1027 :=
  onePair 1026 (pair_covered ret_all_complete scope ranks1026 linked (by decide +kernel) 1026 22 (by decide)
    rows1026 rows2475 actual1026 actual2475 refl1026 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1026))

private theorem pair1027 : RangePair 1027 1028 :=
  onePair 1027 (pair_covered ret_all_complete scope ranks1027 linked (by decide +kernel) 1027 22 (by decide)
    rows1027 rows2474 actual1027 actual2474 refl1027 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1027))

theorem complete : RangePair 1009 1028 := 
  (joinPair (joinPair (joinPair (joinPair pair1009 pair1010) (joinPair pair1011 pair1012)) (joinPair (joinPair pair1013 pair1014) (joinPair pair1015 (joinPair pair1016 pair1017)))) (joinPair (joinPair (joinPair pair1018 pair1019) (joinPair pair1020 (joinPair pair1021 pair1022))) (joinPair (joinPair pair1023 pair1024) (joinPair pair1025 (joinPair pair1026 pair1027)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B1009_1028
