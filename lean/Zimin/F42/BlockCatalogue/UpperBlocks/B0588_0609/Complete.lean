import Zimin.F42.BlockCatalogue.UpperBlocks.B0588_0609.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0588_0609
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk11136 {r : LabelGraph.Row} (h : r ∈ r011136) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11264 {r : LabelGraph.Row} (h : r ∈ r011264) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11392 {r : LabelGraph.Row} (h : r ∈ r011392) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11520 {r : LabelGraph.Row} (h : r ∈ r011520) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk44160 {r : LabelGraph.Row} (h : r ∈ r044160) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44288 {r : LabelGraph.Row} (h : r ∈ r044288) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44416 {r : LabelGraph.Row} (h : r ∈ r044416) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44544 {r : LabelGraph.Row} (h : r ∈ r044544) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src588 : rows588 = (r011136.drop 96).take 18 := by decide +kernel
theorem actual588 (r : LabelGraph.Row) (hr : r ∈ rows588) : r ∈ blockRows := by
  rw [src588] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src589 : rows589 = (r011136.drop 114).take 12 := by decide +kernel
theorem actual589 (r : LabelGraph.Row) (hr : r ∈ rows589) : r ∈ blockRows := by
  rw [src589] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src590 : rows590 = (r011136.drop 126).take 2 ++ (r011264.drop 0).take 9 := by decide +kernel
theorem actual590 (r : LabelGraph.Row) (hr : r ∈ rows590) : r ∈ blockRows := by
  rw [src590] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk11136 (mem_slice rfl h)) (fun h => chunk11264 (mem_slice rfl h))

private theorem src591 : rows591 = (r011264.drop 9).take 15 := by decide +kernel
theorem actual591 (r : LabelGraph.Row) (hr : r ∈ rows591) : r ∈ blockRows := by
  rw [src591] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src592 : rows592 = (r011264.drop 24).take 15 := by decide +kernel
theorem actual592 (r : LabelGraph.Row) (hr : r ∈ rows592) : r ∈ blockRows := by
  rw [src592] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src593 : rows593 = (r011264.drop 39).take 11 := by decide +kernel
theorem actual593 (r : LabelGraph.Row) (hr : r ∈ rows593) : r ∈ blockRows := by
  rw [src593] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src594 : rows594 = (r011264.drop 50).take 15 := by decide +kernel
theorem actual594 (r : LabelGraph.Row) (hr : r ∈ rows594) : r ∈ blockRows := by
  rw [src594] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src595 : rows595 = (r011264.drop 65).take 18 := by decide +kernel
theorem actual595 (r : LabelGraph.Row) (hr : r ∈ rows595) : r ∈ blockRows := by
  rw [src595] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src596 : rows596 = (r011264.drop 83).take 12 := by decide +kernel
theorem actual596 (r : LabelGraph.Row) (hr : r ∈ rows596) : r ∈ blockRows := by
  rw [src596] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src597 : rows597 = (r011264.drop 95).take 15 := by decide +kernel
theorem actual597 (r : LabelGraph.Row) (hr : r ∈ rows597) : r ∈ blockRows := by
  rw [src597] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src598 : rows598 = (r011264.drop 110).take 18 := by decide +kernel
theorem actual598 (r : LabelGraph.Row) (hr : r ∈ rows598) : r ∈ blockRows := by
  rw [src598] at hr
  exact chunk11264 (mem_slice rfl hr)

private theorem src599 : rows599 = (r011392.drop 0).take 12 := by decide +kernel
theorem actual599 (r : LabelGraph.Row) (hr : r ∈ rows599) : r ∈ blockRows := by
  rw [src599] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src600 : rows600 = (r011392.drop 12).take 11 := by decide +kernel
theorem actual600 (r : LabelGraph.Row) (hr : r ∈ rows600) : r ∈ blockRows := by
  rw [src600] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src601 : rows601 = (r011392.drop 23).take 15 := by decide +kernel
theorem actual601 (r : LabelGraph.Row) (hr : r ∈ rows601) : r ∈ blockRows := by
  rw [src601] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src602 : rows602 = (r011392.drop 38).take 15 := by decide +kernel
theorem actual602 (r : LabelGraph.Row) (hr : r ∈ rows602) : r ∈ blockRows := by
  rw [src602] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src603 : rows603 = (r011392.drop 53).take 11 := by decide +kernel
theorem actual603 (r : LabelGraph.Row) (hr : r ∈ rows603) : r ∈ blockRows := by
  rw [src603] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src604 : rows604 = (r011392.drop 64).take 15 := by decide +kernel
theorem actual604 (r : LabelGraph.Row) (hr : r ∈ rows604) : r ∈ blockRows := by
  rw [src604] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src605 : rows605 = (r011392.drop 79).take 18 := by decide +kernel
theorem actual605 (r : LabelGraph.Row) (hr : r ∈ rows605) : r ∈ blockRows := by
  rw [src605] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src606 : rows606 = (r011392.drop 97).take 12 := by decide +kernel
theorem actual606 (r : LabelGraph.Row) (hr : r ∈ rows606) : r ∈ blockRows := by
  rw [src606] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src607 : rows607 = (r011392.drop 109).take 15 := by decide +kernel
theorem actual607 (r : LabelGraph.Row) (hr : r ∈ rows607) : r ∈ blockRows := by
  rw [src607] at hr
  exact chunk11392 (mem_slice rfl hr)

private theorem src608 : rows608 = (r011392.drop 124).take 4 ++ (r011520.drop 0).take 14 := by decide +kernel
theorem actual608 (r : LabelGraph.Row) (hr : r ∈ rows608) : r ∈ blockRows := by
  rw [src608] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk11392 (mem_slice rfl h)) (fun h => chunk11520 (mem_slice rfl h))

private theorem src2893 : rows2893 = (r044160.drop 120).take 8 ++ (r044288.drop 0).take 10 := by decide +kernel
theorem actual2893 (r : LabelGraph.Row) (hr : r ∈ rows2893) : r ∈ blockRows := by
  rw [src2893] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk44160 (mem_slice rfl h)) (fun h => chunk44288 (mem_slice rfl h))

private theorem src2894 : rows2894 = (r044288.drop 10).take 15 := by decide +kernel
theorem actual2894 (r : LabelGraph.Row) (hr : r ∈ rows2894) : r ∈ blockRows := by
  rw [src2894] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2895 : rows2895 = (r044288.drop 25).take 12 := by decide +kernel
theorem actual2895 (r : LabelGraph.Row) (hr : r ∈ rows2895) : r ∈ blockRows := by
  rw [src2895] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2896 : rows2896 = (r044288.drop 37).take 18 := by decide +kernel
theorem actual2896 (r : LabelGraph.Row) (hr : r ∈ rows2896) : r ∈ blockRows := by
  rw [src2896] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2897 : rows2897 = (r044288.drop 55).take 15 := by decide +kernel
theorem actual2897 (r : LabelGraph.Row) (hr : r ∈ rows2897) : r ∈ blockRows := by
  rw [src2897] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2898 : rows2898 = (r044288.drop 70).take 11 := by decide +kernel
theorem actual2898 (r : LabelGraph.Row) (hr : r ∈ rows2898) : r ∈ blockRows := by
  rw [src2898] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2899 : rows2899 = (r044288.drop 81).take 15 := by decide +kernel
theorem actual2899 (r : LabelGraph.Row) (hr : r ∈ rows2899) : r ∈ blockRows := by
  rw [src2899] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2900 : rows2900 = (r044288.drop 96).take 15 := by decide +kernel
theorem actual2900 (r : LabelGraph.Row) (hr : r ∈ rows2900) : r ∈ blockRows := by
  rw [src2900] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2901 : rows2901 = (r044288.drop 111).take 11 := by decide +kernel
theorem actual2901 (r : LabelGraph.Row) (hr : r ∈ rows2901) : r ∈ blockRows := by
  rw [src2901] at hr
  exact chunk44288 (mem_slice rfl hr)

private theorem src2902 : rows2902 = (r044288.drop 122).take 6 ++ (r044416.drop 0).take 6 := by decide +kernel
theorem actual2902 (r : LabelGraph.Row) (hr : r ∈ rows2902) : r ∈ blockRows := by
  rw [src2902] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk44288 (mem_slice rfl h)) (fun h => chunk44416 (mem_slice rfl h))

private theorem src2903 : rows2903 = (r044416.drop 6).take 18 := by decide +kernel
theorem actual2903 (r : LabelGraph.Row) (hr : r ∈ rows2903) : r ∈ blockRows := by
  rw [src2903] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2904 : rows2904 = (r044416.drop 24).take 15 := by decide +kernel
theorem actual2904 (r : LabelGraph.Row) (hr : r ∈ rows2904) : r ∈ blockRows := by
  rw [src2904] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2905 : rows2905 = (r044416.drop 39).take 12 := by decide +kernel
theorem actual2905 (r : LabelGraph.Row) (hr : r ∈ rows2905) : r ∈ blockRows := by
  rw [src2905] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2906 : rows2906 = (r044416.drop 51).take 18 := by decide +kernel
theorem actual2906 (r : LabelGraph.Row) (hr : r ∈ rows2906) : r ∈ blockRows := by
  rw [src2906] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2907 : rows2907 = (r044416.drop 69).take 15 := by decide +kernel
theorem actual2907 (r : LabelGraph.Row) (hr : r ∈ rows2907) : r ∈ blockRows := by
  rw [src2907] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2908 : rows2908 = (r044416.drop 84).take 11 := by decide +kernel
theorem actual2908 (r : LabelGraph.Row) (hr : r ∈ rows2908) : r ∈ blockRows := by
  rw [src2908] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2909 : rows2909 = (r044416.drop 95).take 15 := by decide +kernel
theorem actual2909 (r : LabelGraph.Row) (hr : r ∈ rows2909) : r ∈ blockRows := by
  rw [src2909] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2910 : rows2910 = (r044416.drop 110).take 15 := by decide +kernel
theorem actual2910 (r : LabelGraph.Row) (hr : r ∈ rows2910) : r ∈ blockRows := by
  rw [src2910] at hr
  exact chunk44416 (mem_slice rfl hr)

private theorem src2911 : rows2911 = (r044416.drop 125).take 3 ++ (r044544.drop 0).take 8 := by decide +kernel
theorem actual2911 (r : LabelGraph.Row) (hr : r ∈ rows2911) : r ∈ blockRows := by
  rw [src2911] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk44416 (mem_slice rfl h)) (fun h => chunk44544 (mem_slice rfl h))

private theorem src2912 : rows2912 = (r044544.drop 8).take 12 := by decide +kernel
theorem actual2912 (r : LabelGraph.Row) (hr : r ∈ rows2912) : r ∈ blockRows := by
  rw [src2912] at hr
  exact chunk44544 (mem_slice rfl hr)

private theorem src2913 : rows2913 = (r044544.drop 20).take 18 := by decide +kernel
theorem actual2913 (r : LabelGraph.Row) (hr : r ∈ rows2913) : r ∈ blockRows := by
  rw [src2913] at hr
  exact chunk44544 (mem_slice rfl hr)

theorem refl588 : ∀ r ∈ rows588, ∃ q ∈ rows2913, MirrorRow r q :=
  reflectRow_reached rows588 rows2913 (by decide +kernel)

theorem refl589 : ∀ r ∈ rows589, ∃ q ∈ rows2912, MirrorRow r q :=
  reflectRow_reached rows589 rows2912 (by decide +kernel)

theorem refl590 : ∀ r ∈ rows590, ∃ q ∈ rows2911, MirrorRow r q :=
  reflectRow_reached rows590 rows2911 (by decide +kernel)

theorem refl591 : ∀ r ∈ rows591, ∃ q ∈ rows2910, MirrorRow r q :=
  reflectRow_reached rows591 rows2910 (by decide +kernel)

theorem refl592 : ∀ r ∈ rows592, ∃ q ∈ rows2909, MirrorRow r q :=
  reflectRow_reached rows592 rows2909 (by decide +kernel)

theorem refl593 : ∀ r ∈ rows593, ∃ q ∈ rows2908, MirrorRow r q :=
  reflectRow_reached rows593 rows2908 (by decide +kernel)

theorem refl594 : ∀ r ∈ rows594, ∃ q ∈ rows2907, MirrorRow r q :=
  reflectRow_reached rows594 rows2907 (by decide +kernel)

theorem refl595 : ∀ r ∈ rows595, ∃ q ∈ rows2906, MirrorRow r q :=
  reflectRow_reached rows595 rows2906 (by decide +kernel)

theorem refl596 : ∀ r ∈ rows596, ∃ q ∈ rows2905, MirrorRow r q :=
  reflectRow_reached rows596 rows2905 (by decide +kernel)

theorem refl597 : ∀ r ∈ rows597, ∃ q ∈ rows2904, MirrorRow r q :=
  reflectRow_reached rows597 rows2904 (by decide +kernel)

theorem refl598 : ∀ r ∈ rows598, ∃ q ∈ rows2903, MirrorRow r q :=
  reflectRow_reached rows598 rows2903 (by decide +kernel)

theorem refl599 : ∀ r ∈ rows599, ∃ q ∈ rows2902, MirrorRow r q :=
  reflectRow_reached rows599 rows2902 (by decide +kernel)

theorem refl600 : ∀ r ∈ rows600, ∃ q ∈ rows2901, MirrorRow r q :=
  reflectRow_reached rows600 rows2901 (by decide +kernel)

theorem refl601 : ∀ r ∈ rows601, ∃ q ∈ rows2900, MirrorRow r q :=
  reflectRow_reached rows601 rows2900 (by decide +kernel)

theorem refl602 : ∀ r ∈ rows602, ∃ q ∈ rows2899, MirrorRow r q :=
  reflectRow_reached rows602 rows2899 (by decide +kernel)

theorem refl603 : ∀ r ∈ rows603, ∃ q ∈ rows2898, MirrorRow r q :=
  reflectRow_reached rows603 rows2898 (by decide +kernel)

theorem refl604 : ∀ r ∈ rows604, ∃ q ∈ rows2897, MirrorRow r q :=
  reflectRow_reached rows604 rows2897 (by decide +kernel)

theorem refl605 : ∀ r ∈ rows605, ∃ q ∈ rows2896, MirrorRow r q :=
  reflectRow_reached rows605 rows2896 (by decide +kernel)

theorem refl606 : ∀ r ∈ rows606, ∃ q ∈ rows2895, MirrorRow r q :=
  reflectRow_reached rows606 rows2895 (by decide +kernel)

theorem refl607 : ∀ r ∈ rows607, ∃ q ∈ rows2894, MirrorRow r q :=
  reflectRow_reached rows607 rows2894 (by decide +kernel)

theorem refl608 : ∀ r ∈ rows608, ∃ q ∈ rows2893, MirrorRow r q :=
  reflectRow_reached rows608 rows2893 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair588 : RangePair 588 589 :=
  onePair 588 (pair_covered ret_all_complete scope ranks588 linked (by decide +kernel) 588 22 (by decide)
    rows588 rows2913 actual588 actual2913 refl588 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check588))

private theorem pair589 : RangePair 589 590 :=
  onePair 589 (pair_covered ret_all_complete scope ranks589 linked (by decide +kernel) 589 22 (by decide)
    rows589 rows2912 actual589 actual2912 refl589 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check589))

private theorem pair590 : RangePair 590 591 :=
  onePair 590 (pair_covered ret_all_complete scope ranks590 linked (by decide +kernel) 590 22 (by decide)
    rows590 rows2911 actual590 actual2911 refl590 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check590))

private theorem pair591 : RangePair 591 592 :=
  onePair 591 (pair_covered ret_all_complete scope ranks591 linked (by decide +kernel) 591 22 (by decide)
    rows591 rows2910 actual591 actual2910 refl591 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check591))

private theorem pair592 : RangePair 592 593 :=
  onePair 592 (pair_covered ret_all_complete scope ranks592 linked (by decide +kernel) 592 22 (by decide)
    rows592 rows2909 actual592 actual2909 refl592 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check592))

private theorem pair593 : RangePair 593 594 :=
  onePair 593 (pair_covered ret_all_complete scope ranks593 linked (by decide +kernel) 593 22 (by decide)
    rows593 rows2908 actual593 actual2908 refl593 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check593))

private theorem pair594 : RangePair 594 595 :=
  onePair 594 (pair_covered ret_all_complete scope ranks594 linked (by decide +kernel) 594 22 (by decide)
    rows594 rows2907 actual594 actual2907 refl594 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check594))

private theorem pair595 : RangePair 595 596 :=
  onePair 595 (pair_covered ret_all_complete scope ranks595 linked (by decide +kernel) 595 22 (by decide)
    rows595 rows2906 actual595 actual2906 refl595 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check595))

private theorem pair596 : RangePair 596 597 :=
  onePair 596 (pair_covered ret_all_complete scope ranks596 linked (by decide +kernel) 596 22 (by decide)
    rows596 rows2905 actual596 actual2905 refl596 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check596))

private theorem pair597 : RangePair 597 598 :=
  onePair 597 (pair_covered ret_all_complete scope ranks597 linked (by decide +kernel) 597 22 (by decide)
    rows597 rows2904 actual597 actual2904 refl597 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check597))

private theorem pair598 : RangePair 598 599 :=
  onePair 598 (pair_covered ret_all_complete scope ranks598 linked (by decide +kernel) 598 22 (by decide)
    rows598 rows2903 actual598 actual2903 refl598 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check598))

private theorem pair599 : RangePair 599 600 :=
  onePair 599 (pair_covered ret_all_complete scope ranks599 linked (by decide +kernel) 599 22 (by decide)
    rows599 rows2902 actual599 actual2902 refl599 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check599))

private theorem pair600 : RangePair 600 601 :=
  onePair 600 (pair_covered ret_all_complete scope ranks600 linked (by decide +kernel) 600 22 (by decide)
    rows600 rows2901 actual600 actual2901 refl600 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check600))

private theorem pair601 : RangePair 601 602 :=
  onePair 601 (pair_covered ret_all_complete scope ranks601 linked (by decide +kernel) 601 22 (by decide)
    rows601 rows2900 actual601 actual2900 refl601 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check601))

private theorem pair602 : RangePair 602 603 :=
  onePair 602 (pair_covered ret_all_complete scope ranks602 linked (by decide +kernel) 602 22 (by decide)
    rows602 rows2899 actual602 actual2899 refl602 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check602))

private theorem pair603 : RangePair 603 604 :=
  onePair 603 (pair_covered ret_all_complete scope ranks603 linked (by decide +kernel) 603 22 (by decide)
    rows603 rows2898 actual603 actual2898 refl603 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check603))

private theorem pair604 : RangePair 604 605 :=
  onePair 604 (pair_covered ret_all_complete scope ranks604 linked (by decide +kernel) 604 22 (by decide)
    rows604 rows2897 actual604 actual2897 refl604 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check604))

private theorem pair605 : RangePair 605 606 :=
  onePair 605 (pair_covered ret_all_complete scope ranks605 linked (by decide +kernel) 605 22 (by decide)
    rows605 rows2896 actual605 actual2896 refl605 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check605))

private theorem pair606 : RangePair 606 607 :=
  onePair 606 (pair_covered ret_all_complete scope ranks606 linked (by decide +kernel) 606 22 (by decide)
    rows606 rows2895 actual606 actual2895 refl606 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check606))

private theorem pair607 : RangePair 607 608 :=
  onePair 607 (pair_covered ret_all_complete scope ranks607 linked (by decide +kernel) 607 22 (by decide)
    rows607 rows2894 actual607 actual2894 refl607 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check607))

private theorem pair608 : RangePair 608 609 :=
  onePair 608 (pair_covered ret_all_complete scope ranks608 linked (by decide +kernel) 608 22 (by decide)
    rows608 rows2893 actual608 actual2893 refl608 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check608))

theorem complete : RangePair 588 609 := 
  (joinPair (joinPair (joinPair (joinPair pair588 pair589) (joinPair pair590 (joinPair pair591 pair592))) (joinPair (joinPair pair593 pair594) (joinPair pair595 (joinPair pair596 pair597)))) (joinPair (joinPair (joinPair pair598 pair599) (joinPair pair600 (joinPair pair601 pair602))) (joinPair (joinPair pair603 (joinPair pair604 pair605)) (joinPair pair606 (joinPair pair607 pair608)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0588_0609
