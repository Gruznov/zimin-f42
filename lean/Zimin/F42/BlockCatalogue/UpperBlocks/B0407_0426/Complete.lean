import Zimin.F42.BlockCatalogue.UpperBlocks.B0407_0426.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0407_0426
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk8448 {r : LabelGraph.Row} (h : r ∈ r008448) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk8576 {r : LabelGraph.Row} (h : r ∈ r008576) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk8704 {r : LabelGraph.Row} (h : r ∈ r008704) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk8832 {r : LabelGraph.Row} (h : r ∈ r008832) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk46848 {r : LabelGraph.Row} (h : r ∈ r046848) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk46976 {r : LabelGraph.Row} (h : r ∈ r046976) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk47104 {r : LabelGraph.Row} (h : r ∈ r047104) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk47232 {r : LabelGraph.Row} (h : r ∈ r047232) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src407 : rows407 = (r008448.drop 103).take 25 := by decide +kernel
theorem actual407 (r : LabelGraph.Row) (hr : r ∈ rows407) : r ∈ blockRows := by
  rw [src407] at hr
  exact chunk8448 (mem_slice rfl hr)

private theorem src408 : rows408 = (r008576.drop 0).take 17 := by decide +kernel
theorem actual408 (r : LabelGraph.Row) (hr : r ∈ rows408) : r ∈ blockRows := by
  rw [src408] at hr
  exact chunk8576 (mem_slice rfl hr)

private theorem src409 : rows409 = (r008576.drop 17).take 25 := by decide +kernel
theorem actual409 (r : LabelGraph.Row) (hr : r ∈ rows409) : r ∈ blockRows := by
  rw [src409] at hr
  exact chunk8576 (mem_slice rfl hr)

private theorem src410 : rows410 = (r008576.drop 42).take 25 := by decide +kernel
theorem actual410 (r : LabelGraph.Row) (hr : r ∈ rows410) : r ∈ blockRows := by
  rw [src410] at hr
  exact chunk8576 (mem_slice rfl hr)

private theorem src411 : rows411 = (r008576.drop 67).take 17 := by decide +kernel
theorem actual411 (r : LabelGraph.Row) (hr : r ∈ rows411) : r ∈ blockRows := by
  rw [src411] at hr
  exact chunk8576 (mem_slice rfl hr)

private theorem src412 : rows412 = (r008576.drop 84).take 17 := by decide +kernel
theorem actual412 (r : LabelGraph.Row) (hr : r ∈ rows412) : r ∈ blockRows := by
  rw [src412] at hr
  exact chunk8576 (mem_slice rfl hr)

private theorem src413 : rows413 = (r008576.drop 101).take 17 := by decide +kernel
theorem actual413 (r : LabelGraph.Row) (hr : r ∈ rows413) : r ∈ blockRows := by
  rw [src413] at hr
  exact chunk8576 (mem_slice rfl hr)

private theorem src414 : rows414 = (r008576.drop 118).take 10 ++ (r008704.drop 0).take 15 := by decide +kernel
theorem actual414 (r : LabelGraph.Row) (hr : r ∈ rows414) : r ∈ blockRows := by
  rw [src414] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk8576 (mem_slice rfl h)) (fun h => chunk8704 (mem_slice rfl h))

private theorem src415 : rows415 = (r008704.drop 15).take 25 := by decide +kernel
theorem actual415 (r : LabelGraph.Row) (hr : r ∈ rows415) : r ∈ blockRows := by
  rw [src415] at hr
  exact chunk8704 (mem_slice rfl hr)

private theorem src416 : rows416 = (r008704.drop 40).take 17 := by decide +kernel
theorem actual416 (r : LabelGraph.Row) (hr : r ∈ rows416) : r ∈ blockRows := by
  rw [src416] at hr
  exact chunk8704 (mem_slice rfl hr)

private theorem src417 : rows417 = (r008704.drop 57).take 25 := by decide +kernel
theorem actual417 (r : LabelGraph.Row) (hr : r ∈ rows417) : r ∈ blockRows := by
  rw [src417] at hr
  exact chunk8704 (mem_slice rfl hr)

private theorem src418 : rows418 = (r008704.drop 82).take 17 := by decide +kernel
theorem actual418 (r : LabelGraph.Row) (hr : r ∈ rows418) : r ∈ blockRows := by
  rw [src418] at hr
  exact chunk8704 (mem_slice rfl hr)

private theorem src419 : rows419 = (r008704.drop 99).take 17 := by decide +kernel
theorem actual419 (r : LabelGraph.Row) (hr : r ∈ rows419) : r ∈ blockRows := by
  rw [src419] at hr
  exact chunk8704 (mem_slice rfl hr)

private theorem src420 : rows420 = (r008704.drop 116).take 12 ++ (r008832.drop 0).take 5 := by decide +kernel
theorem actual420 (r : LabelGraph.Row) (hr : r ∈ rows420) : r ∈ blockRows := by
  rw [src420] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk8704 (mem_slice rfl h)) (fun h => chunk8832 (mem_slice rfl h))

private theorem src421 : rows421 = (r008832.drop 5).take 25 := by decide +kernel
theorem actual421 (r : LabelGraph.Row) (hr : r ∈ rows421) : r ∈ blockRows := by
  rw [src421] at hr
  exact chunk8832 (mem_slice rfl hr)

private theorem src422 : rows422 = (r008832.drop 30).take 25 := by decide +kernel
theorem actual422 (r : LabelGraph.Row) (hr : r ∈ rows422) : r ∈ blockRows := by
  rw [src422] at hr
  exact chunk8832 (mem_slice rfl hr)

private theorem src423 : rows423 = (r008832.drop 55).take 7 := by decide +kernel
theorem actual423 (r : LabelGraph.Row) (hr : r ∈ rows423) : r ∈ blockRows := by
  rw [src423] at hr
  exact chunk8832 (mem_slice rfl hr)

private theorem src424 : rows424 = (r008832.drop 62).take 17 := by decide +kernel
theorem actual424 (r : LabelGraph.Row) (hr : r ∈ rows424) : r ∈ blockRows := by
  rw [src424] at hr
  exact chunk8832 (mem_slice rfl hr)

private theorem src425 : rows425 = (r008832.drop 79).take 12 := by decide +kernel
theorem actual425 (r : LabelGraph.Row) (hr : r ∈ rows425) : r ∈ blockRows := by
  rw [src425] at hr
  exact chunk8832 (mem_slice rfl hr)

private theorem src3076 : rows3076 = (r046848.drop 43).take 12 := by decide +kernel
theorem actual3076 (r : LabelGraph.Row) (hr : r ∈ rows3076) : r ∈ blockRows := by
  rw [src3076] at hr
  exact chunk46848 (mem_slice rfl hr)

private theorem src3077 : rows3077 = (r046848.drop 55).take 17 := by decide +kernel
theorem actual3077 (r : LabelGraph.Row) (hr : r ∈ rows3077) : r ∈ blockRows := by
  rw [src3077] at hr
  exact chunk46848 (mem_slice rfl hr)

private theorem src3078 : rows3078 = (r046848.drop 72).take 7 := by decide +kernel
theorem actual3078 (r : LabelGraph.Row) (hr : r ∈ rows3078) : r ∈ blockRows := by
  rw [src3078] at hr
  exact chunk46848 (mem_slice rfl hr)

private theorem src3079 : rows3079 = (r046848.drop 79).take 25 := by decide +kernel
theorem actual3079 (r : LabelGraph.Row) (hr : r ∈ rows3079) : r ∈ blockRows := by
  rw [src3079] at hr
  exact chunk46848 (mem_slice rfl hr)

private theorem src3080 : rows3080 = (r046848.drop 104).take 24 ++ (r046976.drop 0).take 1 := by decide +kernel
theorem actual3080 (r : LabelGraph.Row) (hr : r ∈ rows3080) : r ∈ blockRows := by
  rw [src3080] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk46848 (mem_slice rfl h)) (fun h => chunk46976 (mem_slice rfl h))

private theorem src3081 : rows3081 = (r046976.drop 1).take 17 := by decide +kernel
theorem actual3081 (r : LabelGraph.Row) (hr : r ∈ rows3081) : r ∈ blockRows := by
  rw [src3081] at hr
  exact chunk46976 (mem_slice rfl hr)

private theorem src3082 : rows3082 = (r046976.drop 18).take 17 := by decide +kernel
theorem actual3082 (r : LabelGraph.Row) (hr : r ∈ rows3082) : r ∈ blockRows := by
  rw [src3082] at hr
  exact chunk46976 (mem_slice rfl hr)

private theorem src3083 : rows3083 = (r046976.drop 35).take 17 := by decide +kernel
theorem actual3083 (r : LabelGraph.Row) (hr : r ∈ rows3083) : r ∈ blockRows := by
  rw [src3083] at hr
  exact chunk46976 (mem_slice rfl hr)

private theorem src3084 : rows3084 = (r046976.drop 52).take 25 := by decide +kernel
theorem actual3084 (r : LabelGraph.Row) (hr : r ∈ rows3084) : r ∈ blockRows := by
  rw [src3084] at hr
  exact chunk46976 (mem_slice rfl hr)

private theorem src3085 : rows3085 = (r046976.drop 77).take 17 := by decide +kernel
theorem actual3085 (r : LabelGraph.Row) (hr : r ∈ rows3085) : r ∈ blockRows := by
  rw [src3085] at hr
  exact chunk46976 (mem_slice rfl hr)

private theorem src3086 : rows3086 = (r046976.drop 94).take 25 := by decide +kernel
theorem actual3086 (r : LabelGraph.Row) (hr : r ∈ rows3086) : r ∈ blockRows := by
  rw [src3086] at hr
  exact chunk46976 (mem_slice rfl hr)

private theorem src3087 : rows3087 = (r046976.drop 119).take 9 ++ (r047104.drop 0).take 16 := by decide +kernel
theorem actual3087 (r : LabelGraph.Row) (hr : r ∈ rows3087) : r ∈ blockRows := by
  rw [src3087] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk46976 (mem_slice rfl h)) (fun h => chunk47104 (mem_slice rfl h))

private theorem src3088 : rows3088 = (r047104.drop 16).take 17 := by decide +kernel
theorem actual3088 (r : LabelGraph.Row) (hr : r ∈ rows3088) : r ∈ blockRows := by
  rw [src3088] at hr
  exact chunk47104 (mem_slice rfl hr)

private theorem src3089 : rows3089 = (r047104.drop 33).take 17 := by decide +kernel
theorem actual3089 (r : LabelGraph.Row) (hr : r ∈ rows3089) : r ∈ blockRows := by
  rw [src3089] at hr
  exact chunk47104 (mem_slice rfl hr)

private theorem src3090 : rows3090 = (r047104.drop 50).take 17 := by decide +kernel
theorem actual3090 (r : LabelGraph.Row) (hr : r ∈ rows3090) : r ∈ blockRows := by
  rw [src3090] at hr
  exact chunk47104 (mem_slice rfl hr)

private theorem src3091 : rows3091 = (r047104.drop 67).take 25 := by decide +kernel
theorem actual3091 (r : LabelGraph.Row) (hr : r ∈ rows3091) : r ∈ blockRows := by
  rw [src3091] at hr
  exact chunk47104 (mem_slice rfl hr)

private theorem src3092 : rows3092 = (r047104.drop 92).take 25 := by decide +kernel
theorem actual3092 (r : LabelGraph.Row) (hr : r ∈ rows3092) : r ∈ blockRows := by
  rw [src3092] at hr
  exact chunk47104 (mem_slice rfl hr)

private theorem src3093 : rows3093 = (r047104.drop 117).take 11 ++ (r047232.drop 0).take 6 := by decide +kernel
theorem actual3093 (r : LabelGraph.Row) (hr : r ∈ rows3093) : r ∈ blockRows := by
  rw [src3093] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk47104 (mem_slice rfl h)) (fun h => chunk47232 (mem_slice rfl h))

private theorem src3094 : rows3094 = (r047232.drop 6).take 25 := by decide +kernel
theorem actual3094 (r : LabelGraph.Row) (hr : r ∈ rows3094) : r ∈ blockRows := by
  rw [src3094] at hr
  exact chunk47232 (mem_slice rfl hr)

theorem refl407 : ∀ r ∈ rows407, ∃ q ∈ rows3094, MirrorRow r q :=
  reflectRow_reached rows407 rows3094 (by decide +kernel)

theorem refl408 : ∀ r ∈ rows408, ∃ q ∈ rows3093, MirrorRow r q :=
  reflectRow_reached rows408 rows3093 (by decide +kernel)

theorem refl409 : ∀ r ∈ rows409, ∃ q ∈ rows3092, MirrorRow r q :=
  reflectRow_reached rows409 rows3092 (by decide +kernel)

theorem refl410 : ∀ r ∈ rows410, ∃ q ∈ rows3091, MirrorRow r q :=
  reflectRow_reached rows410 rows3091 (by decide +kernel)

theorem refl411 : ∀ r ∈ rows411, ∃ q ∈ rows3090, MirrorRow r q :=
  reflectRow_reached rows411 rows3090 (by decide +kernel)

theorem refl412 : ∀ r ∈ rows412, ∃ q ∈ rows3089, MirrorRow r q :=
  reflectRow_reached rows412 rows3089 (by decide +kernel)

theorem refl413 : ∀ r ∈ rows413, ∃ q ∈ rows3088, MirrorRow r q :=
  reflectRow_reached rows413 rows3088 (by decide +kernel)

theorem refl414 : ∀ r ∈ rows414, ∃ q ∈ rows3087, MirrorRow r q :=
  reflectRow_reached rows414 rows3087 (by decide +kernel)

theorem refl415 : ∀ r ∈ rows415, ∃ q ∈ rows3086, MirrorRow r q :=
  reflectRow_reached rows415 rows3086 (by decide +kernel)

theorem refl416 : ∀ r ∈ rows416, ∃ q ∈ rows3085, MirrorRow r q :=
  reflectRow_reached rows416 rows3085 (by decide +kernel)

theorem refl417 : ∀ r ∈ rows417, ∃ q ∈ rows3084, MirrorRow r q :=
  reflectRow_reached rows417 rows3084 (by decide +kernel)

theorem refl418 : ∀ r ∈ rows418, ∃ q ∈ rows3083, MirrorRow r q :=
  reflectRow_reached rows418 rows3083 (by decide +kernel)

theorem refl419 : ∀ r ∈ rows419, ∃ q ∈ rows3082, MirrorRow r q :=
  reflectRow_reached rows419 rows3082 (by decide +kernel)

theorem refl420 : ∀ r ∈ rows420, ∃ q ∈ rows3081, MirrorRow r q :=
  reflectRow_reached rows420 rows3081 (by decide +kernel)

theorem refl421 : ∀ r ∈ rows421, ∃ q ∈ rows3080, MirrorRow r q :=
  reflectRow_reached rows421 rows3080 (by decide +kernel)

theorem refl422 : ∀ r ∈ rows422, ∃ q ∈ rows3079, MirrorRow r q :=
  reflectRow_reached rows422 rows3079 (by decide +kernel)

theorem refl423 : ∀ r ∈ rows423, ∃ q ∈ rows3078, MirrorRow r q :=
  reflectRow_reached rows423 rows3078 (by decide +kernel)

theorem refl424 : ∀ r ∈ rows424, ∃ q ∈ rows3077, MirrorRow r q :=
  reflectRow_reached rows424 rows3077 (by decide +kernel)

theorem refl425 : ∀ r ∈ rows425, ∃ q ∈ rows3076, MirrorRow r q :=
  reflectRow_reached rows425 rows3076 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair407 : RangePair 407 408 :=
  onePair 407 (pair_covered ret_all_complete scope ranks407 linked (by decide +kernel) 407 22 (by decide)
    rows407 rows3094 actual407 actual3094 refl407 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check407))

private theorem pair408 : RangePair 408 409 :=
  onePair 408 (pair_covered ret_all_complete scope ranks408 linked (by decide +kernel) 408 22 (by decide)
    rows408 rows3093 actual408 actual3093 refl408 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check408))

private theorem pair409 : RangePair 409 410 :=
  onePair 409 (pair_covered ret_all_complete scope ranks409 linked (by decide +kernel) 409 22 (by decide)
    rows409 rows3092 actual409 actual3092 refl409 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check409))

private theorem pair410 : RangePair 410 411 :=
  onePair 410 (pair_covered ret_all_complete scope ranks410 linked (by decide +kernel) 410 22 (by decide)
    rows410 rows3091 actual410 actual3091 refl410 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check410))

private theorem pair411 : RangePair 411 412 :=
  onePair 411 (pair_covered ret_all_complete scope ranks411 linked (by decide +kernel) 411 22 (by decide)
    rows411 rows3090 actual411 actual3090 refl411 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check411))

private theorem pair412 : RangePair 412 413 :=
  onePair 412 (pair_covered ret_all_complete scope ranks412 linked (by decide +kernel) 412 22 (by decide)
    rows412 rows3089 actual412 actual3089 refl412 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check412))

private theorem pair413 : RangePair 413 414 :=
  onePair 413 (pair_covered ret_all_complete scope ranks413 linked (by decide +kernel) 413 22 (by decide)
    rows413 rows3088 actual413 actual3088 refl413 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check413))

private theorem pair414 : RangePair 414 415 :=
  onePair 414 (pair_covered ret_all_complete scope ranks414 linked (by decide +kernel) 414 22 (by decide)
    rows414 rows3087 actual414 actual3087 refl414 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check414))

private theorem pair415 : RangePair 415 416 :=
  onePair 415 (pair_covered ret_all_complete scope ranks415 linked (by decide +kernel) 415 22 (by decide)
    rows415 rows3086 actual415 actual3086 refl415 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check415))

private theorem pair416 : RangePair 416 417 :=
  onePair 416 (pair_covered ret_all_complete scope ranks416 linked (by decide +kernel) 416 22 (by decide)
    rows416 rows3085 actual416 actual3085 refl416 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check416))

private theorem pair417 : RangePair 417 418 :=
  onePair 417 (pair_covered ret_all_complete scope ranks417 linked (by decide +kernel) 417 22 (by decide)
    rows417 rows3084 actual417 actual3084 refl417 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check417))

private theorem pair418 : RangePair 418 419 :=
  onePair 418 (pair_covered ret_all_complete scope ranks418 linked (by decide +kernel) 418 22 (by decide)
    rows418 rows3083 actual418 actual3083 refl418 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check418))

private theorem pair419 : RangePair 419 420 :=
  onePair 419 (pair_covered ret_all_complete scope ranks419 linked (by decide +kernel) 419 22 (by decide)
    rows419 rows3082 actual419 actual3082 refl419 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check419))

private theorem pair420 : RangePair 420 421 :=
  onePair 420 (pair_covered ret_all_complete scope ranks420 linked (by decide +kernel) 420 22 (by decide)
    rows420 rows3081 actual420 actual3081 refl420 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check420))

private theorem pair421 : RangePair 421 422 :=
  onePair 421 (pair_covered ret_all_complete scope ranks421 linked (by decide +kernel) 421 22 (by decide)
    rows421 rows3080 actual421 actual3080 refl421 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check421))

private theorem pair422 : RangePair 422 423 :=
  onePair 422 (pair_covered ret_all_complete scope ranks422 linked (by decide +kernel) 422 22 (by decide)
    rows422 rows3079 actual422 actual3079 refl422 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check422))

private theorem pair423 : RangePair 423 424 :=
  onePair 423 (pair_covered ret_all_complete scope ranks423 linked (by decide +kernel) 423 22 (by decide)
    rows423 rows3078 actual423 actual3078 refl423 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check423))

private theorem pair424 : RangePair 424 425 :=
  onePair 424 (pair_covered ret_all_complete scope ranks424 linked (by decide +kernel) 424 22 (by decide)
    rows424 rows3077 actual424 actual3077 refl424 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check424))

private theorem pair425 : RangePair 425 426 :=
  onePair 425 (pair_covered ret_all_complete scope ranks425 linked (by decide +kernel) 425 22 (by decide)
    rows425 rows3076 actual425 actual3076 refl425 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check425))

theorem complete : RangePair 407 426 := 
  (joinPair (joinPair (joinPair (joinPair pair407 pair408) (joinPair pair409 pair410)) (joinPair (joinPair pair411 pair412) (joinPair pair413 (joinPair pair414 pair415)))) (joinPair (joinPair (joinPair pair416 pair417) (joinPair pair418 (joinPair pair419 pair420))) (joinPair (joinPair pair421 pair422) (joinPair pair423 (joinPair pair424 pair425)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0407_0426
