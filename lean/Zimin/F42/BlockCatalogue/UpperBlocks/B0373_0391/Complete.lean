import Zimin.F42.BlockCatalogue.UpperBlocks.B0373_0391.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0373_0391
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk7808 {r : LabelGraph.Row} (h : r ∈ r007808) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7936 {r : LabelGraph.Row} (h : r ∈ r007936) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk8064 {r : LabelGraph.Row} (h : r ∈ r008064) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk8192 {r : LabelGraph.Row} (h : r ∈ r008192) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk47488 {r : LabelGraph.Row} (h : r ∈ r047488) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk47616 {r : LabelGraph.Row} (h : r ∈ r047616) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk47744 {r : LabelGraph.Row} (h : r ∈ r047744) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk47872 {r : LabelGraph.Row} (h : r ∈ r047872) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src373 : rows373 = (r007808.drop 37).take 25 := by decide +kernel
theorem actual373 (r : LabelGraph.Row) (hr : r ∈ rows373) : r ∈ blockRows := by
  rw [src373] at hr
  exact chunk7808 (mem_slice rfl hr)

private theorem src374 : rows374 = (r007808.drop 62).take 25 := by decide +kernel
theorem actual374 (r : LabelGraph.Row) (hr : r ∈ rows374) : r ∈ blockRows := by
  rw [src374] at hr
  exact chunk7808 (mem_slice rfl hr)

private theorem src375 : rows375 = (r007808.drop 87).take 17 := by decide +kernel
theorem actual375 (r : LabelGraph.Row) (hr : r ∈ rows375) : r ∈ blockRows := by
  rw [src375] at hr
  exact chunk7808 (mem_slice rfl hr)

private theorem src376 : rows376 = (r007808.drop 104).take 24 ++ (r007936.drop 0).take 1 := by decide +kernel
theorem actual376 (r : LabelGraph.Row) (hr : r ∈ rows376) : r ∈ blockRows := by
  rw [src376] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk7808 (mem_slice rfl h)) (fun h => chunk7936 (mem_slice rfl h))

private theorem src377 : rows377 = (r007936.drop 1).take 17 := by decide +kernel
theorem actual377 (r : LabelGraph.Row) (hr : r ∈ rows377) : r ∈ blockRows := by
  rw [src377] at hr
  exact chunk7936 (mem_slice rfl hr)

private theorem src378 : rows378 = (r007936.drop 18).take 17 := by decide +kernel
theorem actual378 (r : LabelGraph.Row) (hr : r ∈ rows378) : r ∈ blockRows := by
  rw [src378] at hr
  exact chunk7936 (mem_slice rfl hr)

private theorem src379 : rows379 = (r007936.drop 35).take 17 := by decide +kernel
theorem actual379 (r : LabelGraph.Row) (hr : r ∈ rows379) : r ∈ blockRows := by
  rw [src379] at hr
  exact chunk7936 (mem_slice rfl hr)

private theorem src380 : rows380 = (r007936.drop 52).take 25 := by decide +kernel
theorem actual380 (r : LabelGraph.Row) (hr : r ∈ rows380) : r ∈ blockRows := by
  rw [src380] at hr
  exact chunk7936 (mem_slice rfl hr)

private theorem src381 : rows381 = (r007936.drop 77).take 25 := by decide +kernel
theorem actual381 (r : LabelGraph.Row) (hr : r ∈ rows381) : r ∈ blockRows := by
  rw [src381] at hr
  exact chunk7936 (mem_slice rfl hr)

private theorem src382 : rows382 = (r007936.drop 102).take 9 := by decide +kernel
theorem actual382 (r : LabelGraph.Row) (hr : r ∈ rows382) : r ∈ blockRows := by
  rw [src382] at hr
  exact chunk7936 (mem_slice rfl hr)

private theorem src383 : rows383 = (r007936.drop 111).take 17 := by decide +kernel
theorem actual383 (r : LabelGraph.Row) (hr : r ∈ rows383) : r ∈ blockRows := by
  rw [src383] at hr
  exact chunk7936 (mem_slice rfl hr)

private theorem src384 : rows384 = (r008064.drop 0).take 17 := by decide +kernel
theorem actual384 (r : LabelGraph.Row) (hr : r ∈ rows384) : r ∈ blockRows := by
  rw [src384] at hr
  exact chunk8064 (mem_slice rfl hr)

private theorem src385 : rows385 = (r008064.drop 17).take 25 := by decide +kernel
theorem actual385 (r : LabelGraph.Row) (hr : r ∈ rows385) : r ∈ blockRows := by
  rw [src385] at hr
  exact chunk8064 (mem_slice rfl hr)

private theorem src386 : rows386 = (r008064.drop 42).take 25 := by decide +kernel
theorem actual386 (r : LabelGraph.Row) (hr : r ∈ rows386) : r ∈ blockRows := by
  rw [src386] at hr
  exact chunk8064 (mem_slice rfl hr)

private theorem src387 : rows387 = (r008064.drop 67).take 17 := by decide +kernel
theorem actual387 (r : LabelGraph.Row) (hr : r ∈ rows387) : r ∈ blockRows := by
  rw [src387] at hr
  exact chunk8064 (mem_slice rfl hr)

private theorem src388 : rows388 = (r008064.drop 84).take 17 := by decide +kernel
theorem actual388 (r : LabelGraph.Row) (hr : r ∈ rows388) : r ∈ blockRows := by
  rw [src388] at hr
  exact chunk8064 (mem_slice rfl hr)

private theorem src389 : rows389 = (r008064.drop 101).take 17 := by decide +kernel
theorem actual389 (r : LabelGraph.Row) (hr : r ∈ rows389) : r ∈ blockRows := by
  rw [src389] at hr
  exact chunk8064 (mem_slice rfl hr)

private theorem src390 : rows390 = (r008064.drop 118).take 10 ++ (r008192.drop 0).take 15 := by decide +kernel
theorem actual390 (r : LabelGraph.Row) (hr : r ∈ rows390) : r ∈ blockRows := by
  rw [src390] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk8064 (mem_slice rfl h)) (fun h => chunk8192 (mem_slice rfl h))

private theorem src3111 : rows3111 = (r047488.drop 119).take 9 ++ (r047616.drop 0).take 16 := by decide +kernel
theorem actual3111 (r : LabelGraph.Row) (hr : r ∈ rows3111) : r ∈ blockRows := by
  rw [src3111] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk47488 (mem_slice rfl h)) (fun h => chunk47616 (mem_slice rfl h))

private theorem src3112 : rows3112 = (r047616.drop 16).take 17 := by decide +kernel
theorem actual3112 (r : LabelGraph.Row) (hr : r ∈ rows3112) : r ∈ blockRows := by
  rw [src3112] at hr
  exact chunk47616 (mem_slice rfl hr)

private theorem src3113 : rows3113 = (r047616.drop 33).take 17 := by decide +kernel
theorem actual3113 (r : LabelGraph.Row) (hr : r ∈ rows3113) : r ∈ blockRows := by
  rw [src3113] at hr
  exact chunk47616 (mem_slice rfl hr)

private theorem src3114 : rows3114 = (r047616.drop 50).take 17 := by decide +kernel
theorem actual3114 (r : LabelGraph.Row) (hr : r ∈ rows3114) : r ∈ blockRows := by
  rw [src3114] at hr
  exact chunk47616 (mem_slice rfl hr)

private theorem src3115 : rows3115 = (r047616.drop 67).take 25 := by decide +kernel
theorem actual3115 (r : LabelGraph.Row) (hr : r ∈ rows3115) : r ∈ blockRows := by
  rw [src3115] at hr
  exact chunk47616 (mem_slice rfl hr)

private theorem src3116 : rows3116 = (r047616.drop 92).take 25 := by decide +kernel
theorem actual3116 (r : LabelGraph.Row) (hr : r ∈ rows3116) : r ∈ blockRows := by
  rw [src3116] at hr
  exact chunk47616 (mem_slice rfl hr)

private theorem src3117 : rows3117 = (r047616.drop 117).take 11 ++ (r047744.drop 0).take 6 := by decide +kernel
theorem actual3117 (r : LabelGraph.Row) (hr : r ∈ rows3117) : r ∈ blockRows := by
  rw [src3117] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk47616 (mem_slice rfl h)) (fun h => chunk47744 (mem_slice rfl h))

private theorem src3118 : rows3118 = (r047744.drop 6).take 17 := by decide +kernel
theorem actual3118 (r : LabelGraph.Row) (hr : r ∈ rows3118) : r ∈ blockRows := by
  rw [src3118] at hr
  exact chunk47744 (mem_slice rfl hr)

private theorem src3119 : rows3119 = (r047744.drop 23).take 9 := by decide +kernel
theorem actual3119 (r : LabelGraph.Row) (hr : r ∈ rows3119) : r ∈ blockRows := by
  rw [src3119] at hr
  exact chunk47744 (mem_slice rfl hr)

private theorem src3120 : rows3120 = (r047744.drop 32).take 25 := by decide +kernel
theorem actual3120 (r : LabelGraph.Row) (hr : r ∈ rows3120) : r ∈ blockRows := by
  rw [src3120] at hr
  exact chunk47744 (mem_slice rfl hr)

private theorem src3121 : rows3121 = (r047744.drop 57).take 25 := by decide +kernel
theorem actual3121 (r : LabelGraph.Row) (hr : r ∈ rows3121) : r ∈ blockRows := by
  rw [src3121] at hr
  exact chunk47744 (mem_slice rfl hr)

private theorem src3122 : rows3122 = (r047744.drop 82).take 17 := by decide +kernel
theorem actual3122 (r : LabelGraph.Row) (hr : r ∈ rows3122) : r ∈ blockRows := by
  rw [src3122] at hr
  exact chunk47744 (mem_slice rfl hr)

private theorem src3123 : rows3123 = (r047744.drop 99).take 17 := by decide +kernel
theorem actual3123 (r : LabelGraph.Row) (hr : r ∈ rows3123) : r ∈ blockRows := by
  rw [src3123] at hr
  exact chunk47744 (mem_slice rfl hr)

private theorem src3124 : rows3124 = (r047744.drop 116).take 12 ++ (r047872.drop 0).take 5 := by decide +kernel
theorem actual3124 (r : LabelGraph.Row) (hr : r ∈ rows3124) : r ∈ blockRows := by
  rw [src3124] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk47744 (mem_slice rfl h)) (fun h => chunk47872 (mem_slice rfl h))

private theorem src3125 : rows3125 = (r047872.drop 5).take 25 := by decide +kernel
theorem actual3125 (r : LabelGraph.Row) (hr : r ∈ rows3125) : r ∈ blockRows := by
  rw [src3125] at hr
  exact chunk47872 (mem_slice rfl hr)

private theorem src3126 : rows3126 = (r047872.drop 30).take 17 := by decide +kernel
theorem actual3126 (r : LabelGraph.Row) (hr : r ∈ rows3126) : r ∈ blockRows := by
  rw [src3126] at hr
  exact chunk47872 (mem_slice rfl hr)

private theorem src3127 : rows3127 = (r047872.drop 47).take 25 := by decide +kernel
theorem actual3127 (r : LabelGraph.Row) (hr : r ∈ rows3127) : r ∈ blockRows := by
  rw [src3127] at hr
  exact chunk47872 (mem_slice rfl hr)

private theorem src3128 : rows3128 = (r047872.drop 72).take 25 := by decide +kernel
theorem actual3128 (r : LabelGraph.Row) (hr : r ∈ rows3128) : r ∈ blockRows := by
  rw [src3128] at hr
  exact chunk47872 (mem_slice rfl hr)

theorem refl373 : ∀ r ∈ rows373, ∃ q ∈ rows3128, MirrorRow r q :=
  reflectRow_reached rows373 rows3128 (by decide +kernel)

theorem refl374 : ∀ r ∈ rows374, ∃ q ∈ rows3127, MirrorRow r q :=
  reflectRow_reached rows374 rows3127 (by decide +kernel)

theorem refl375 : ∀ r ∈ rows375, ∃ q ∈ rows3126, MirrorRow r q :=
  reflectRow_reached rows375 rows3126 (by decide +kernel)

theorem refl376 : ∀ r ∈ rows376, ∃ q ∈ rows3125, MirrorRow r q :=
  reflectRow_reached rows376 rows3125 (by decide +kernel)

theorem refl377 : ∀ r ∈ rows377, ∃ q ∈ rows3124, MirrorRow r q :=
  reflectRow_reached rows377 rows3124 (by decide +kernel)

theorem refl378 : ∀ r ∈ rows378, ∃ q ∈ rows3123, MirrorRow r q :=
  reflectRow_reached rows378 rows3123 (by decide +kernel)

theorem refl379 : ∀ r ∈ rows379, ∃ q ∈ rows3122, MirrorRow r q :=
  reflectRow_reached rows379 rows3122 (by decide +kernel)

theorem refl380 : ∀ r ∈ rows380, ∃ q ∈ rows3121, MirrorRow r q :=
  reflectRow_reached rows380 rows3121 (by decide +kernel)

theorem refl381 : ∀ r ∈ rows381, ∃ q ∈ rows3120, MirrorRow r q :=
  reflectRow_reached rows381 rows3120 (by decide +kernel)

theorem refl382 : ∀ r ∈ rows382, ∃ q ∈ rows3119, MirrorRow r q :=
  reflectRow_reached rows382 rows3119 (by decide +kernel)

theorem refl383 : ∀ r ∈ rows383, ∃ q ∈ rows3118, MirrorRow r q :=
  reflectRow_reached rows383 rows3118 (by decide +kernel)

theorem refl384 : ∀ r ∈ rows384, ∃ q ∈ rows3117, MirrorRow r q :=
  reflectRow_reached rows384 rows3117 (by decide +kernel)

theorem refl385 : ∀ r ∈ rows385, ∃ q ∈ rows3116, MirrorRow r q :=
  reflectRow_reached rows385 rows3116 (by decide +kernel)

theorem refl386 : ∀ r ∈ rows386, ∃ q ∈ rows3115, MirrorRow r q :=
  reflectRow_reached rows386 rows3115 (by decide +kernel)

theorem refl387 : ∀ r ∈ rows387, ∃ q ∈ rows3114, MirrorRow r q :=
  reflectRow_reached rows387 rows3114 (by decide +kernel)

theorem refl388 : ∀ r ∈ rows388, ∃ q ∈ rows3113, MirrorRow r q :=
  reflectRow_reached rows388 rows3113 (by decide +kernel)

theorem refl389 : ∀ r ∈ rows389, ∃ q ∈ rows3112, MirrorRow r q :=
  reflectRow_reached rows389 rows3112 (by decide +kernel)

theorem refl390 : ∀ r ∈ rows390, ∃ q ∈ rows3111, MirrorRow r q :=
  reflectRow_reached rows390 rows3111 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair373 : RangePair 373 374 :=
  onePair 373 (pair_covered ret_all_complete scope ranks373 linked (by decide +kernel) 373 22 (by decide)
    rows373 rows3128 actual373 actual3128 refl373 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check373))

private theorem pair374 : RangePair 374 375 :=
  onePair 374 (pair_covered ret_all_complete scope ranks374 linked (by decide +kernel) 374 22 (by decide)
    rows374 rows3127 actual374 actual3127 refl374 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check374))

private theorem pair375 : RangePair 375 376 :=
  onePair 375 (pair_covered ret_all_complete scope ranks375 linked (by decide +kernel) 375 22 (by decide)
    rows375 rows3126 actual375 actual3126 refl375 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check375))

private theorem pair376 : RangePair 376 377 :=
  onePair 376 (pair_covered ret_all_complete scope ranks376 linked (by decide +kernel) 376 22 (by decide)
    rows376 rows3125 actual376 actual3125 refl376 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check376))

private theorem pair377 : RangePair 377 378 :=
  onePair 377 (pair_covered ret_all_complete scope ranks377 linked (by decide +kernel) 377 22 (by decide)
    rows377 rows3124 actual377 actual3124 refl377 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check377))

private theorem pair378 : RangePair 378 379 :=
  onePair 378 (pair_covered ret_all_complete scope ranks378 linked (by decide +kernel) 378 22 (by decide)
    rows378 rows3123 actual378 actual3123 refl378 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check378))

private theorem pair379 : RangePair 379 380 :=
  onePair 379 (pair_covered ret_all_complete scope ranks379 linked (by decide +kernel) 379 22 (by decide)
    rows379 rows3122 actual379 actual3122 refl379 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check379))

private theorem pair380 : RangePair 380 381 :=
  onePair 380 (pair_covered ret_all_complete scope ranks380 linked (by decide +kernel) 380 22 (by decide)
    rows380 rows3121 actual380 actual3121 refl380 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check380))

private theorem pair381 : RangePair 381 382 :=
  onePair 381 (pair_covered ret_all_complete scope ranks381 linked (by decide +kernel) 381 22 (by decide)
    rows381 rows3120 actual381 actual3120 refl381 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check381))

private theorem pair382 : RangePair 382 383 :=
  onePair 382 (pair_covered ret_all_complete scope ranks382 linked (by decide +kernel) 382 22 (by decide)
    rows382 rows3119 actual382 actual3119 refl382 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check382))

private theorem pair383 : RangePair 383 384 :=
  onePair 383 (pair_covered ret_all_complete scope ranks383 linked (by decide +kernel) 383 22 (by decide)
    rows383 rows3118 actual383 actual3118 refl383 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check383))

private theorem pair384 : RangePair 384 385 :=
  onePair 384 (pair_covered ret_all_complete scope ranks384 linked (by decide +kernel) 384 22 (by decide)
    rows384 rows3117 actual384 actual3117 refl384 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check384))

private theorem pair385 : RangePair 385 386 :=
  onePair 385 (pair_covered ret_all_complete scope ranks385 linked (by decide +kernel) 385 22 (by decide)
    rows385 rows3116 actual385 actual3116 refl385 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check385))

private theorem pair386 : RangePair 386 387 :=
  onePair 386 (pair_covered ret_all_complete scope ranks386 linked (by decide +kernel) 386 22 (by decide)
    rows386 rows3115 actual386 actual3115 refl386 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check386))

private theorem pair387 : RangePair 387 388 :=
  onePair 387 (pair_covered ret_all_complete scope ranks387 linked (by decide +kernel) 387 22 (by decide)
    rows387 rows3114 actual387 actual3114 refl387 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check387))

private theorem pair388 : RangePair 388 389 :=
  onePair 388 (pair_covered ret_all_complete scope ranks388 linked (by decide +kernel) 388 22 (by decide)
    rows388 rows3113 actual388 actual3113 refl388 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check388))

private theorem pair389 : RangePair 389 390 :=
  onePair 389 (pair_covered ret_all_complete scope ranks389 linked (by decide +kernel) 389 22 (by decide)
    rows389 rows3112 actual389 actual3112 refl389 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check389))

private theorem pair390 : RangePair 390 391 :=
  onePair 390 (pair_covered ret_all_complete scope ranks390 linked (by decide +kernel) 390 22 (by decide)
    rows390 rows3111 actual390 actual3111 refl390 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check390))

theorem complete : RangePair 373 391 := 
  (joinPair (joinPair (joinPair (joinPair pair373 pair374) (joinPair pair375 pair376)) (joinPair (joinPair pair377 pair378) (joinPair pair379 (joinPair pair380 pair381)))) (joinPair (joinPair (joinPair pair382 pair383) (joinPair pair384 pair385)) (joinPair (joinPair pair386 pair387) (joinPair pair388 (joinPair pair389 pair390)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0373_0391
