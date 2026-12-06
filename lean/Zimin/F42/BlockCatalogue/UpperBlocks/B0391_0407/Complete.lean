import Zimin.F42.BlockCatalogue.UpperBlocks.B0391_0407.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0391_0407
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk8192 {r : LabelGraph.Row} (h : r ∈ r008192) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk8320 {r : LabelGraph.Row} (h : r ∈ r008320) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk8448 {r : LabelGraph.Row} (h : r ∈ r008448) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk47232 {r : LabelGraph.Row} (h : r ∈ r047232) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk47360 {r : LabelGraph.Row} (h : r ∈ r047360) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk47488 {r : LabelGraph.Row} (h : r ∈ r047488) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src391 : rows391 = (r008192.drop 15).take 25 := by decide +kernel
theorem actual391 (r : LabelGraph.Row) (hr : r ∈ rows391) : r ∈ blockRows := by
  rw [src391] at hr
  exact chunk8192 (mem_slice rfl hr)

private theorem src392 : rows392 = (r008192.drop 40).take 25 := by decide +kernel
theorem actual392 (r : LabelGraph.Row) (hr : r ∈ rows392) : r ∈ blockRows := by
  rw [src392] at hr
  exact chunk8192 (mem_slice rfl hr)

private theorem src393 : rows393 = (r008192.drop 65).take 17 := by decide +kernel
theorem actual393 (r : LabelGraph.Row) (hr : r ∈ rows393) : r ∈ blockRows := by
  rw [src393] at hr
  exact chunk8192 (mem_slice rfl hr)

private theorem src394 : rows394 = (r008192.drop 82).take 17 := by decide +kernel
theorem actual394 (r : LabelGraph.Row) (hr : r ∈ rows394) : r ∈ blockRows := by
  rw [src394] at hr
  exact chunk8192 (mem_slice rfl hr)

private theorem src395 : rows395 = (r008192.drop 99).take 17 := by decide +kernel
theorem actual395 (r : LabelGraph.Row) (hr : r ∈ rows395) : r ∈ blockRows := by
  rw [src395] at hr
  exact chunk8192 (mem_slice rfl hr)

private theorem src396 : rows396 = (r008192.drop 116).take 12 ++ (r008320.drop 0).take 5 := by decide +kernel
theorem actual396 (r : LabelGraph.Row) (hr : r ∈ rows396) : r ∈ blockRows := by
  rw [src396] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk8192 (mem_slice rfl h)) (fun h => chunk8320 (mem_slice rfl h))

private theorem src397 : rows397 = (r008320.drop 5).take 25 := by decide +kernel
theorem actual397 (r : LabelGraph.Row) (hr : r ∈ rows397) : r ∈ blockRows := by
  rw [src397] at hr
  exact chunk8320 (mem_slice rfl hr)

private theorem src398 : rows398 = (r008320.drop 30).take 25 := by decide +kernel
theorem actual398 (r : LabelGraph.Row) (hr : r ∈ rows398) : r ∈ blockRows := by
  rw [src398] at hr
  exact chunk8320 (mem_slice rfl hr)

private theorem src399 : rows399 = (r008320.drop 55).take 25 := by decide +kernel
theorem actual399 (r : LabelGraph.Row) (hr : r ∈ rows399) : r ∈ blockRows := by
  rw [src399] at hr
  exact chunk8320 (mem_slice rfl hr)

private theorem src400 : rows400 = (r008320.drop 80).take 25 := by decide +kernel
theorem actual400 (r : LabelGraph.Row) (hr : r ∈ rows400) : r ∈ blockRows := by
  rw [src400] at hr
  exact chunk8320 (mem_slice rfl hr)

private theorem src401 : rows401 = (r008320.drop 105).take 17 := by decide +kernel
theorem actual401 (r : LabelGraph.Row) (hr : r ∈ rows401) : r ∈ blockRows := by
  rw [src401] at hr
  exact chunk8320 (mem_slice rfl hr)

private theorem src402 : rows402 = (r008320.drop 122).take 6 ++ (r008448.drop 0).take 19 := by decide +kernel
theorem actual402 (r : LabelGraph.Row) (hr : r ∈ rows402) : r ∈ blockRows := by
  rw [src402] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk8320 (mem_slice rfl h)) (fun h => chunk8448 (mem_slice rfl h))

private theorem src403 : rows403 = (r008448.drop 19).take 17 := by decide +kernel
theorem actual403 (r : LabelGraph.Row) (hr : r ∈ rows403) : r ∈ blockRows := by
  rw [src403] at hr
  exact chunk8448 (mem_slice rfl hr)

private theorem src404 : rows404 = (r008448.drop 36).take 17 := by decide +kernel
theorem actual404 (r : LabelGraph.Row) (hr : r ∈ rows404) : r ∈ blockRows := by
  rw [src404] at hr
  exact chunk8448 (mem_slice rfl hr)

private theorem src405 : rows405 = (r008448.drop 53).take 25 := by decide +kernel
theorem actual405 (r : LabelGraph.Row) (hr : r ∈ rows405) : r ∈ blockRows := by
  rw [src405] at hr
  exact chunk8448 (mem_slice rfl hr)

private theorem src406 : rows406 = (r008448.drop 78).take 25 := by decide +kernel
theorem actual406 (r : LabelGraph.Row) (hr : r ∈ rows406) : r ∈ blockRows := by
  rw [src406] at hr
  exact chunk8448 (mem_slice rfl hr)

private theorem src3095 : rows3095 = (r047232.drop 31).take 25 := by decide +kernel
theorem actual3095 (r : LabelGraph.Row) (hr : r ∈ rows3095) : r ∈ blockRows := by
  rw [src3095] at hr
  exact chunk47232 (mem_slice rfl hr)

private theorem src3096 : rows3096 = (r047232.drop 56).take 25 := by decide +kernel
theorem actual3096 (r : LabelGraph.Row) (hr : r ∈ rows3096) : r ∈ blockRows := by
  rw [src3096] at hr
  exact chunk47232 (mem_slice rfl hr)

private theorem src3097 : rows3097 = (r047232.drop 81).take 17 := by decide +kernel
theorem actual3097 (r : LabelGraph.Row) (hr : r ∈ rows3097) : r ∈ blockRows := by
  rw [src3097] at hr
  exact chunk47232 (mem_slice rfl hr)

private theorem src3098 : rows3098 = (r047232.drop 98).take 17 := by decide +kernel
theorem actual3098 (r : LabelGraph.Row) (hr : r ∈ rows3098) : r ∈ blockRows := by
  rw [src3098] at hr
  exact chunk47232 (mem_slice rfl hr)

private theorem src3099 : rows3099 = (r047232.drop 115).take 13 ++ (r047360.drop 0).take 12 := by decide +kernel
theorem actual3099 (r : LabelGraph.Row) (hr : r ∈ rows3099) : r ∈ blockRows := by
  rw [src3099] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk47232 (mem_slice rfl h)) (fun h => chunk47360 (mem_slice rfl h))

private theorem src3100 : rows3100 = (r047360.drop 12).take 17 := by decide +kernel
theorem actual3100 (r : LabelGraph.Row) (hr : r ∈ rows3100) : r ∈ blockRows := by
  rw [src3100] at hr
  exact chunk47360 (mem_slice rfl hr)

private theorem src3101 : rows3101 = (r047360.drop 29).take 25 := by decide +kernel
theorem actual3101 (r : LabelGraph.Row) (hr : r ∈ rows3101) : r ∈ blockRows := by
  rw [src3101] at hr
  exact chunk47360 (mem_slice rfl hr)

private theorem src3102 : rows3102 = (r047360.drop 54).take 25 := by decide +kernel
theorem actual3102 (r : LabelGraph.Row) (hr : r ∈ rows3102) : r ∈ blockRows := by
  rw [src3102] at hr
  exact chunk47360 (mem_slice rfl hr)

private theorem src3103 : rows3103 = (r047360.drop 79).take 25 := by decide +kernel
theorem actual3103 (r : LabelGraph.Row) (hr : r ∈ rows3103) : r ∈ blockRows := by
  rw [src3103] at hr
  exact chunk47360 (mem_slice rfl hr)

private theorem src3104 : rows3104 = (r047360.drop 104).take 24 ++ (r047488.drop 0).take 1 := by decide +kernel
theorem actual3104 (r : LabelGraph.Row) (hr : r ∈ rows3104) : r ∈ blockRows := by
  rw [src3104] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk47360 (mem_slice rfl h)) (fun h => chunk47488 (mem_slice rfl h))

private theorem src3105 : rows3105 = (r047488.drop 1).take 17 := by decide +kernel
theorem actual3105 (r : LabelGraph.Row) (hr : r ∈ rows3105) : r ∈ blockRows := by
  rw [src3105] at hr
  exact chunk47488 (mem_slice rfl hr)

private theorem src3106 : rows3106 = (r047488.drop 18).take 17 := by decide +kernel
theorem actual3106 (r : LabelGraph.Row) (hr : r ∈ rows3106) : r ∈ blockRows := by
  rw [src3106] at hr
  exact chunk47488 (mem_slice rfl hr)

private theorem src3107 : rows3107 = (r047488.drop 35).take 17 := by decide +kernel
theorem actual3107 (r : LabelGraph.Row) (hr : r ∈ rows3107) : r ∈ blockRows := by
  rw [src3107] at hr
  exact chunk47488 (mem_slice rfl hr)

private theorem src3108 : rows3108 = (r047488.drop 52).take 17 := by decide +kernel
theorem actual3108 (r : LabelGraph.Row) (hr : r ∈ rows3108) : r ∈ blockRows := by
  rw [src3108] at hr
  exact chunk47488 (mem_slice rfl hr)

private theorem src3109 : rows3109 = (r047488.drop 69).take 25 := by decide +kernel
theorem actual3109 (r : LabelGraph.Row) (hr : r ∈ rows3109) : r ∈ blockRows := by
  rw [src3109] at hr
  exact chunk47488 (mem_slice rfl hr)

private theorem src3110 : rows3110 = (r047488.drop 94).take 25 := by decide +kernel
theorem actual3110 (r : LabelGraph.Row) (hr : r ∈ rows3110) : r ∈ blockRows := by
  rw [src3110] at hr
  exact chunk47488 (mem_slice rfl hr)

theorem refl391 : ∀ r ∈ rows391, ∃ q ∈ rows3110, MirrorRow r q :=
  reflectRow_reached rows391 rows3110 (by decide +kernel)

theorem refl392 : ∀ r ∈ rows392, ∃ q ∈ rows3109, MirrorRow r q :=
  reflectRow_reached rows392 rows3109 (by decide +kernel)

theorem refl393 : ∀ r ∈ rows393, ∃ q ∈ rows3108, MirrorRow r q :=
  reflectRow_reached rows393 rows3108 (by decide +kernel)

theorem refl394 : ∀ r ∈ rows394, ∃ q ∈ rows3107, MirrorRow r q :=
  reflectRow_reached rows394 rows3107 (by decide +kernel)

theorem refl395 : ∀ r ∈ rows395, ∃ q ∈ rows3106, MirrorRow r q :=
  reflectRow_reached rows395 rows3106 (by decide +kernel)

theorem refl396 : ∀ r ∈ rows396, ∃ q ∈ rows3105, MirrorRow r q :=
  reflectRow_reached rows396 rows3105 (by decide +kernel)

theorem refl397 : ∀ r ∈ rows397, ∃ q ∈ rows3104, MirrorRow r q :=
  reflectRow_reached rows397 rows3104 (by decide +kernel)

theorem refl398 : ∀ r ∈ rows398, ∃ q ∈ rows3103, MirrorRow r q :=
  reflectRow_reached rows398 rows3103 (by decide +kernel)

theorem refl399 : ∀ r ∈ rows399, ∃ q ∈ rows3102, MirrorRow r q :=
  reflectRow_reached rows399 rows3102 (by decide +kernel)

theorem refl400 : ∀ r ∈ rows400, ∃ q ∈ rows3101, MirrorRow r q :=
  reflectRow_reached rows400 rows3101 (by decide +kernel)

theorem refl401 : ∀ r ∈ rows401, ∃ q ∈ rows3100, MirrorRow r q :=
  reflectRow_reached rows401 rows3100 (by decide +kernel)

theorem refl402 : ∀ r ∈ rows402, ∃ q ∈ rows3099, MirrorRow r q :=
  reflectRow_reached rows402 rows3099 (by decide +kernel)

theorem refl403 : ∀ r ∈ rows403, ∃ q ∈ rows3098, MirrorRow r q :=
  reflectRow_reached rows403 rows3098 (by decide +kernel)

theorem refl404 : ∀ r ∈ rows404, ∃ q ∈ rows3097, MirrorRow r q :=
  reflectRow_reached rows404 rows3097 (by decide +kernel)

theorem refl405 : ∀ r ∈ rows405, ∃ q ∈ rows3096, MirrorRow r q :=
  reflectRow_reached rows405 rows3096 (by decide +kernel)

theorem refl406 : ∀ r ∈ rows406, ∃ q ∈ rows3095, MirrorRow r q :=
  reflectRow_reached rows406 rows3095 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair391 : RangePair 391 392 :=
  onePair 391 (pair_covered ret_all_complete scope ranks391 linked (by decide +kernel) 391 22 (by decide)
    rows391 rows3110 actual391 actual3110 refl391 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check391))

private theorem pair392 : RangePair 392 393 :=
  onePair 392 (pair_covered ret_all_complete scope ranks392 linked (by decide +kernel) 392 22 (by decide)
    rows392 rows3109 actual392 actual3109 refl392 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check392))

private theorem pair393 : RangePair 393 394 :=
  onePair 393 (pair_covered ret_all_complete scope ranks393 linked (by decide +kernel) 393 22 (by decide)
    rows393 rows3108 actual393 actual3108 refl393 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check393))

private theorem pair394 : RangePair 394 395 :=
  onePair 394 (pair_covered ret_all_complete scope ranks394 linked (by decide +kernel) 394 22 (by decide)
    rows394 rows3107 actual394 actual3107 refl394 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check394))

private theorem pair395 : RangePair 395 396 :=
  onePair 395 (pair_covered ret_all_complete scope ranks395 linked (by decide +kernel) 395 22 (by decide)
    rows395 rows3106 actual395 actual3106 refl395 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check395))

private theorem pair396 : RangePair 396 397 :=
  onePair 396 (pair_covered ret_all_complete scope ranks396 linked (by decide +kernel) 396 22 (by decide)
    rows396 rows3105 actual396 actual3105 refl396 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check396))

private theorem pair397 : RangePair 397 398 :=
  onePair 397 (pair_covered ret_all_complete scope ranks397 linked (by decide +kernel) 397 22 (by decide)
    rows397 rows3104 actual397 actual3104 refl397 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check397))

private theorem pair398 : RangePair 398 399 :=
  onePair 398 (pair_covered ret_all_complete scope ranks398 linked (by decide +kernel) 398 22 (by decide)
    rows398 rows3103 actual398 actual3103 refl398 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check398))

private theorem pair399 : RangePair 399 400 :=
  onePair 399 (pair_covered ret_all_complete scope ranks399 linked (by decide +kernel) 399 22 (by decide)
    rows399 rows3102 actual399 actual3102 refl399 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check399))

private theorem pair400 : RangePair 400 401 :=
  onePair 400 (pair_covered ret_all_complete scope ranks400 linked (by decide +kernel) 400 22 (by decide)
    rows400 rows3101 actual400 actual3101 refl400 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check400))

private theorem pair401 : RangePair 401 402 :=
  onePair 401 (pair_covered ret_all_complete scope ranks401 linked (by decide +kernel) 401 22 (by decide)
    rows401 rows3100 actual401 actual3100 refl401 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check401))

private theorem pair402 : RangePair 402 403 :=
  onePair 402 (pair_covered ret_all_complete scope ranks402 linked (by decide +kernel) 402 22 (by decide)
    rows402 rows3099 actual402 actual3099 refl402 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check402))

private theorem pair403 : RangePair 403 404 :=
  onePair 403 (pair_covered ret_all_complete scope ranks403 linked (by decide +kernel) 403 22 (by decide)
    rows403 rows3098 actual403 actual3098 refl403 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check403))

private theorem pair404 : RangePair 404 405 :=
  onePair 404 (pair_covered ret_all_complete scope ranks404 linked (by decide +kernel) 404 22 (by decide)
    rows404 rows3097 actual404 actual3097 refl404 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check404))

private theorem pair405 : RangePair 405 406 :=
  onePair 405 (pair_covered ret_all_complete scope ranks405 linked (by decide +kernel) 405 22 (by decide)
    rows405 rows3096 actual405 actual3096 refl405 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check405))

private theorem pair406 : RangePair 406 407 :=
  onePair 406 (pair_covered ret_all_complete scope ranks406 linked (by decide +kernel) 406 22 (by decide)
    rows406 rows3095 actual406 actual3095 refl406 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check406))

theorem complete : RangePair 391 407 := 
  (joinPair (joinPair (joinPair (joinPair pair391 pair392) (joinPair pair393 pair394)) (joinPair (joinPair pair395 pair396) (joinPair pair397 pair398))) (joinPair (joinPair (joinPair pair399 pair400) (joinPair pair401 pair402)) (joinPair (joinPair pair403 pair404) (joinPair pair405 pair406))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0391_0407
