import Zimin.F42.BlockCatalogue.UpperBlocks.B0548_0568.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0548_0568
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk10624 {r : LabelGraph.Row} (h : r ∈ r010624) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk10752 {r : LabelGraph.Row} (h : r ∈ r010752) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk10880 {r : LabelGraph.Row} (h : r ∈ r010880) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk44800 {r : LabelGraph.Row} (h : r ∈ r044800) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44928 {r : LabelGraph.Row} (h : r ∈ r044928) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk45056 {r : LabelGraph.Row} (h : r ∈ r045056) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src548 : rows548 = (r010624.drop 38).take 15 := by decide +kernel
theorem actual548 (r : LabelGraph.Row) (hr : r ∈ rows548) : r ∈ blockRows := by
  rw [src548] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src549 : rows549 = (r010624.drop 53).take 7 := by decide +kernel
theorem actual549 (r : LabelGraph.Row) (hr : r ∈ rows549) : r ∈ blockRows := by
  rw [src549] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src550 : rows550 = (r010624.drop 60).take 17 := by decide +kernel
theorem actual550 (r : LabelGraph.Row) (hr : r ∈ rows550) : r ∈ blockRows := by
  rw [src550] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src551 : rows551 = (r010624.drop 77).take 12 := by decide +kernel
theorem actual551 (r : LabelGraph.Row) (hr : r ∈ rows551) : r ∈ blockRows := by
  rw [src551] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src552 : rows552 = (r010624.drop 89).take 15 := by decide +kernel
theorem actual552 (r : LabelGraph.Row) (hr : r ∈ rows552) : r ∈ blockRows := by
  rw [src552] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src553 : rows553 = (r010624.drop 104).take 15 := by decide +kernel
theorem actual553 (r : LabelGraph.Row) (hr : r ∈ rows553) : r ∈ blockRows := by
  rw [src553] at hr
  exact chunk10624 (mem_slice rfl hr)

private theorem src554 : rows554 = (r010624.drop 119).take 9 ++ (r010752.drop 0).take 6 := by decide +kernel
theorem actual554 (r : LabelGraph.Row) (hr : r ∈ rows554) : r ∈ blockRows := by
  rw [src554] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk10624 (mem_slice rfl h)) (fun h => chunk10752 (mem_slice rfl h))

private theorem src555 : rows555 = (r010752.drop 6).take 15 := by decide +kernel
theorem actual555 (r : LabelGraph.Row) (hr : r ∈ rows555) : r ∈ blockRows := by
  rw [src555] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src556 : rows556 = (r010752.drop 21).take 11 := by decide +kernel
theorem actual556 (r : LabelGraph.Row) (hr : r ∈ rows556) : r ∈ blockRows := by
  rw [src556] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src557 : rows557 = (r010752.drop 32).take 15 := by decide +kernel
theorem actual557 (r : LabelGraph.Row) (hr : r ∈ rows557) : r ∈ blockRows := by
  rw [src557] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src558 : rows558 = (r010752.drop 47).take 15 := by decide +kernel
theorem actual558 (r : LabelGraph.Row) (hr : r ∈ rows558) : r ∈ blockRows := by
  rw [src558] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src559 : rows559 = (r010752.drop 62).take 15 := by decide +kernel
theorem actual559 (r : LabelGraph.Row) (hr : r ∈ rows559) : r ∈ blockRows := by
  rw [src559] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src560 : rows560 = (r010752.drop 77).take 15 := by decide +kernel
theorem actual560 (r : LabelGraph.Row) (hr : r ∈ rows560) : r ∈ blockRows := by
  rw [src560] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src561 : rows561 = (r010752.drop 92).take 17 := by decide +kernel
theorem actual561 (r : LabelGraph.Row) (hr : r ∈ rows561) : r ∈ blockRows := by
  rw [src561] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src562 : rows562 = (r010752.drop 109).take 11 := by decide +kernel
theorem actual562 (r : LabelGraph.Row) (hr : r ∈ rows562) : r ∈ blockRows := by
  rw [src562] at hr
  exact chunk10752 (mem_slice rfl hr)

private theorem src563 : rows563 = (r010752.drop 120).take 8 ++ (r010880.drop 0).take 4 := by decide +kernel
theorem actual563 (r : LabelGraph.Row) (hr : r ∈ rows563) : r ∈ blockRows := by
  rw [src563] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk10752 (mem_slice rfl h)) (fun h => chunk10880 (mem_slice rfl h))

private theorem src564 : rows564 = (r010880.drop 4).take 15 := by decide +kernel
theorem actual564 (r : LabelGraph.Row) (hr : r ∈ rows564) : r ∈ blockRows := by
  rw [src564] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src565 : rows565 = (r010880.drop 19).take 15 := by decide +kernel
theorem actual565 (r : LabelGraph.Row) (hr : r ∈ rows565) : r ∈ blockRows := by
  rw [src565] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src566 : rows566 = (r010880.drop 34).take 15 := by decide +kernel
theorem actual566 (r : LabelGraph.Row) (hr : r ∈ rows566) : r ∈ blockRows := by
  rw [src566] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src567 : rows567 = (r010880.drop 49).take 15 := by decide +kernel
theorem actual567 (r : LabelGraph.Row) (hr : r ∈ rows567) : r ∈ blockRows := by
  rw [src567] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src2934 : rows2934 = (r044800.drop 70).take 15 := by decide +kernel
theorem actual2934 (r : LabelGraph.Row) (hr : r ∈ rows2934) : r ∈ blockRows := by
  rw [src2934] at hr
  exact chunk44800 (mem_slice rfl hr)

private theorem src2935 : rows2935 = (r044800.drop 85).take 15 := by decide +kernel
theorem actual2935 (r : LabelGraph.Row) (hr : r ∈ rows2935) : r ∈ blockRows := by
  rw [src2935] at hr
  exact chunk44800 (mem_slice rfl hr)

private theorem src2936 : rows2936 = (r044800.drop 100).take 15 := by decide +kernel
theorem actual2936 (r : LabelGraph.Row) (hr : r ∈ rows2936) : r ∈ blockRows := by
  rw [src2936] at hr
  exact chunk44800 (mem_slice rfl hr)

private theorem src2937 : rows2937 = (r044800.drop 115).take 13 ++ (r044928.drop 0).take 2 := by decide +kernel
theorem actual2937 (r : LabelGraph.Row) (hr : r ∈ rows2937) : r ∈ blockRows := by
  rw [src2937] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk44800 (mem_slice rfl h)) (fun h => chunk44928 (mem_slice rfl h))

private theorem src2938 : rows2938 = (r044928.drop 2).take 12 := by decide +kernel
theorem actual2938 (r : LabelGraph.Row) (hr : r ∈ rows2938) : r ∈ blockRows := by
  rw [src2938] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2939 : rows2939 = (r044928.drop 14).take 11 := by decide +kernel
theorem actual2939 (r : LabelGraph.Row) (hr : r ∈ rows2939) : r ∈ blockRows := by
  rw [src2939] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2940 : rows2940 = (r044928.drop 25).take 17 := by decide +kernel
theorem actual2940 (r : LabelGraph.Row) (hr : r ∈ rows2940) : r ∈ blockRows := by
  rw [src2940] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2941 : rows2941 = (r044928.drop 42).take 15 := by decide +kernel
theorem actual2941 (r : LabelGraph.Row) (hr : r ∈ rows2941) : r ∈ blockRows := by
  rw [src2941] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2942 : rows2942 = (r044928.drop 57).take 15 := by decide +kernel
theorem actual2942 (r : LabelGraph.Row) (hr : r ∈ rows2942) : r ∈ blockRows := by
  rw [src2942] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2943 : rows2943 = (r044928.drop 72).take 15 := by decide +kernel
theorem actual2943 (r : LabelGraph.Row) (hr : r ∈ rows2943) : r ∈ blockRows := by
  rw [src2943] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2944 : rows2944 = (r044928.drop 87).take 15 := by decide +kernel
theorem actual2944 (r : LabelGraph.Row) (hr : r ∈ rows2944) : r ∈ blockRows := by
  rw [src2944] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2945 : rows2945 = (r044928.drop 102).take 11 := by decide +kernel
theorem actual2945 (r : LabelGraph.Row) (hr : r ∈ rows2945) : r ∈ blockRows := by
  rw [src2945] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2946 : rows2946 = (r044928.drop 113).take 15 := by decide +kernel
theorem actual2946 (r : LabelGraph.Row) (hr : r ∈ rows2946) : r ∈ blockRows := by
  rw [src2946] at hr
  exact chunk44928 (mem_slice rfl hr)

private theorem src2947 : rows2947 = (r045056.drop 0).take 15 := by decide +kernel
theorem actual2947 (r : LabelGraph.Row) (hr : r ∈ rows2947) : r ∈ blockRows := by
  rw [src2947] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2948 : rows2948 = (r045056.drop 15).take 15 := by decide +kernel
theorem actual2948 (r : LabelGraph.Row) (hr : r ∈ rows2948) : r ∈ blockRows := by
  rw [src2948] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2949 : rows2949 = (r045056.drop 30).take 15 := by decide +kernel
theorem actual2949 (r : LabelGraph.Row) (hr : r ∈ rows2949) : r ∈ blockRows := by
  rw [src2949] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2950 : rows2950 = (r045056.drop 45).take 12 := by decide +kernel
theorem actual2950 (r : LabelGraph.Row) (hr : r ∈ rows2950) : r ∈ blockRows := by
  rw [src2950] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2951 : rows2951 = (r045056.drop 57).take 17 := by decide +kernel
theorem actual2951 (r : LabelGraph.Row) (hr : r ∈ rows2951) : r ∈ blockRows := by
  rw [src2951] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2952 : rows2952 = (r045056.drop 74).take 7 := by decide +kernel
theorem actual2952 (r : LabelGraph.Row) (hr : r ∈ rows2952) : r ∈ blockRows := by
  rw [src2952] at hr
  exact chunk45056 (mem_slice rfl hr)

private theorem src2953 : rows2953 = (r045056.drop 81).take 15 := by decide +kernel
theorem actual2953 (r : LabelGraph.Row) (hr : r ∈ rows2953) : r ∈ blockRows := by
  rw [src2953] at hr
  exact chunk45056 (mem_slice rfl hr)

theorem refl548 : ∀ r ∈ rows548, ∃ q ∈ rows2953, MirrorRow r q :=
  reflectRow_reached rows548 rows2953 (by decide +kernel)

theorem refl549 : ∀ r ∈ rows549, ∃ q ∈ rows2952, MirrorRow r q :=
  reflectRow_reached rows549 rows2952 (by decide +kernel)

theorem refl550 : ∀ r ∈ rows550, ∃ q ∈ rows2951, MirrorRow r q :=
  reflectRow_reached rows550 rows2951 (by decide +kernel)

theorem refl551 : ∀ r ∈ rows551, ∃ q ∈ rows2950, MirrorRow r q :=
  reflectRow_reached rows551 rows2950 (by decide +kernel)

theorem refl552 : ∀ r ∈ rows552, ∃ q ∈ rows2949, MirrorRow r q :=
  reflectRow_reached rows552 rows2949 (by decide +kernel)

theorem refl553 : ∀ r ∈ rows553, ∃ q ∈ rows2948, MirrorRow r q :=
  reflectRow_reached rows553 rows2948 (by decide +kernel)

theorem refl554 : ∀ r ∈ rows554, ∃ q ∈ rows2947, MirrorRow r q :=
  reflectRow_reached rows554 rows2947 (by decide +kernel)

theorem refl555 : ∀ r ∈ rows555, ∃ q ∈ rows2946, MirrorRow r q :=
  reflectRow_reached rows555 rows2946 (by decide +kernel)

theorem refl556 : ∀ r ∈ rows556, ∃ q ∈ rows2945, MirrorRow r q :=
  reflectRow_reached rows556 rows2945 (by decide +kernel)

theorem refl557 : ∀ r ∈ rows557, ∃ q ∈ rows2944, MirrorRow r q :=
  reflectRow_reached rows557 rows2944 (by decide +kernel)

theorem refl558 : ∀ r ∈ rows558, ∃ q ∈ rows2943, MirrorRow r q :=
  reflectRow_reached rows558 rows2943 (by decide +kernel)

theorem refl559 : ∀ r ∈ rows559, ∃ q ∈ rows2942, MirrorRow r q :=
  reflectRow_reached rows559 rows2942 (by decide +kernel)

theorem refl560 : ∀ r ∈ rows560, ∃ q ∈ rows2941, MirrorRow r q :=
  reflectRow_reached rows560 rows2941 (by decide +kernel)

theorem refl561 : ∀ r ∈ rows561, ∃ q ∈ rows2940, MirrorRow r q :=
  reflectRow_reached rows561 rows2940 (by decide +kernel)

theorem refl562 : ∀ r ∈ rows562, ∃ q ∈ rows2939, MirrorRow r q :=
  reflectRow_reached rows562 rows2939 (by decide +kernel)

theorem refl563 : ∀ r ∈ rows563, ∃ q ∈ rows2938, MirrorRow r q :=
  reflectRow_reached rows563 rows2938 (by decide +kernel)

theorem refl564 : ∀ r ∈ rows564, ∃ q ∈ rows2937, MirrorRow r q :=
  reflectRow_reached rows564 rows2937 (by decide +kernel)

theorem refl565 : ∀ r ∈ rows565, ∃ q ∈ rows2936, MirrorRow r q :=
  reflectRow_reached rows565 rows2936 (by decide +kernel)

theorem refl566 : ∀ r ∈ rows566, ∃ q ∈ rows2935, MirrorRow r q :=
  reflectRow_reached rows566 rows2935 (by decide +kernel)

theorem refl567 : ∀ r ∈ rows567, ∃ q ∈ rows2934, MirrorRow r q :=
  reflectRow_reached rows567 rows2934 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair548 : RangePair 548 549 :=
  onePair 548 (pair_covered ret_all_complete scope ranks548 linked (by decide +kernel) 548 22 (by decide)
    rows548 rows2953 actual548 actual2953 refl548 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check548))

private theorem pair549 : RangePair 549 550 :=
  onePair 549 (pair_covered ret_all_complete scope ranks549 linked (by decide +kernel) 549 22 (by decide)
    rows549 rows2952 actual549 actual2952 refl549 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check549))

private theorem pair550 : RangePair 550 551 :=
  onePair 550 (pair_covered ret_all_complete scope ranks550 linked (by decide +kernel) 550 22 (by decide)
    rows550 rows2951 actual550 actual2951 refl550 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check550))

private theorem pair551 : RangePair 551 552 :=
  onePair 551 (pair_covered ret_all_complete scope ranks551 linked (by decide +kernel) 551 22 (by decide)
    rows551 rows2950 actual551 actual2950 refl551 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check551))

private theorem pair552 : RangePair 552 553 :=
  onePair 552 (pair_covered ret_all_complete scope ranks552 linked (by decide +kernel) 552 22 (by decide)
    rows552 rows2949 actual552 actual2949 refl552 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check552))

private theorem pair553 : RangePair 553 554 :=
  onePair 553 (pair_covered ret_all_complete scope ranks553 linked (by decide +kernel) 553 22 (by decide)
    rows553 rows2948 actual553 actual2948 refl553 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check553))

private theorem pair554 : RangePair 554 555 :=
  onePair 554 (pair_covered ret_all_complete scope ranks554 linked (by decide +kernel) 554 22 (by decide)
    rows554 rows2947 actual554 actual2947 refl554 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check554))

private theorem pair555 : RangePair 555 556 :=
  onePair 555 (pair_covered ret_all_complete scope ranks555 linked (by decide +kernel) 555 22 (by decide)
    rows555 rows2946 actual555 actual2946 refl555 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check555))

private theorem pair556 : RangePair 556 557 :=
  onePair 556 (pair_covered ret_all_complete scope ranks556 linked (by decide +kernel) 556 22 (by decide)
    rows556 rows2945 actual556 actual2945 refl556 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check556))

private theorem pair557 : RangePair 557 558 :=
  onePair 557 (pair_covered ret_all_complete scope ranks557 linked (by decide +kernel) 557 22 (by decide)
    rows557 rows2944 actual557 actual2944 refl557 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check557))

private theorem pair558 : RangePair 558 559 :=
  onePair 558 (pair_covered ret_all_complete scope ranks558 linked (by decide +kernel) 558 22 (by decide)
    rows558 rows2943 actual558 actual2943 refl558 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check558))

private theorem pair559 : RangePair 559 560 :=
  onePair 559 (pair_covered ret_all_complete scope ranks559 linked (by decide +kernel) 559 22 (by decide)
    rows559 rows2942 actual559 actual2942 refl559 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check559))

private theorem pair560 : RangePair 560 561 :=
  onePair 560 (pair_covered ret_all_complete scope ranks560 linked (by decide +kernel) 560 22 (by decide)
    rows560 rows2941 actual560 actual2941 refl560 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check560))

private theorem pair561 : RangePair 561 562 :=
  onePair 561 (pair_covered ret_all_complete scope ranks561 linked (by decide +kernel) 561 22 (by decide)
    rows561 rows2940 actual561 actual2940 refl561 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check561))

private theorem pair562 : RangePair 562 563 :=
  onePair 562 (pair_covered ret_all_complete scope ranks562 linked (by decide +kernel) 562 22 (by decide)
    rows562 rows2939 actual562 actual2939 refl562 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check562))

private theorem pair563 : RangePair 563 564 :=
  onePair 563 (pair_covered ret_all_complete scope ranks563 linked (by decide +kernel) 563 22 (by decide)
    rows563 rows2938 actual563 actual2938 refl563 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check563))

private theorem pair564 : RangePair 564 565 :=
  onePair 564 (pair_covered ret_all_complete scope ranks564 linked (by decide +kernel) 564 22 (by decide)
    rows564 rows2937 actual564 actual2937 refl564 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check564))

private theorem pair565 : RangePair 565 566 :=
  onePair 565 (pair_covered ret_all_complete scope ranks565 linked (by decide +kernel) 565 22 (by decide)
    rows565 rows2936 actual565 actual2936 refl565 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check565))

private theorem pair566 : RangePair 566 567 :=
  onePair 566 (pair_covered ret_all_complete scope ranks566 linked (by decide +kernel) 566 22 (by decide)
    rows566 rows2935 actual566 actual2935 refl566 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check566))

private theorem pair567 : RangePair 567 568 :=
  onePair 567 (pair_covered ret_all_complete scope ranks567 linked (by decide +kernel) 567 22 (by decide)
    rows567 rows2934 actual567 actual2934 refl567 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check567))

theorem complete : RangePair 548 568 := 
  (joinPair (joinPair (joinPair (joinPair pair548 pair549) (joinPair pair550 (joinPair pair551 pair552))) (joinPair (joinPair pair553 pair554) (joinPair pair555 (joinPair pair556 pair557)))) (joinPair (joinPair (joinPair pair558 pair559) (joinPair pair560 (joinPair pair561 pair562))) (joinPair (joinPair pair563 pair564) (joinPair pair565 (joinPair pair566 pair567)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0548_0568
