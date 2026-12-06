import Zimin.F42.BlockCatalogue.UpperBlocks.B0568_0588.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0568_0588
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk10880 {r : LabelGraph.Row} (h : r ∈ r010880) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11008 {r : LabelGraph.Row} (h : r ∈ r011008) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11136 {r : LabelGraph.Row} (h : r ∈ r011136) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk44544 {r : LabelGraph.Row} (h : r ∈ r044544) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44672 {r : LabelGraph.Row} (h : r ∈ r044672) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44800 {r : LabelGraph.Row} (h : r ∈ r044800) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src568 : rows568 = (r010880.drop 64).take 15 := by decide +kernel
theorem actual568 (r : LabelGraph.Row) (hr : r ∈ rows568) : r ∈ blockRows := by
  rw [src568] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src569 : rows569 = (r010880.drop 79).take 15 := by decide +kernel
theorem actual569 (r : LabelGraph.Row) (hr : r ∈ rows569) : r ∈ blockRows := by
  rw [src569] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src570 : rows570 = (r010880.drop 94).take 15 := by decide +kernel
theorem actual570 (r : LabelGraph.Row) (hr : r ∈ rows570) : r ∈ blockRows := by
  rw [src570] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src571 : rows571 = (r010880.drop 109).take 15 := by decide +kernel
theorem actual571 (r : LabelGraph.Row) (hr : r ∈ rows571) : r ∈ blockRows := by
  rw [src571] at hr
  exact chunk10880 (mem_slice rfl hr)

private theorem src572 : rows572 = (r010880.drop 124).take 4 ++ (r011008.drop 0).take 11 := by decide +kernel
theorem actual572 (r : LabelGraph.Row) (hr : r ∈ rows572) : r ∈ blockRows := by
  rw [src572] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk10880 (mem_slice rfl h)) (fun h => chunk11008 (mem_slice rfl h))

private theorem src573 : rows573 = (r011008.drop 11).take 11 := by decide +kernel
theorem actual573 (r : LabelGraph.Row) (hr : r ∈ rows573) : r ∈ blockRows := by
  rw [src573] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src574 : rows574 = (r011008.drop 22).take 15 := by decide +kernel
theorem actual574 (r : LabelGraph.Row) (hr : r ∈ rows574) : r ∈ blockRows := by
  rw [src574] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src575 : rows575 = (r011008.drop 37).take 18 := by decide +kernel
theorem actual575 (r : LabelGraph.Row) (hr : r ∈ rows575) : r ∈ blockRows := by
  rw [src575] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src576 : rows576 = (r011008.drop 55).take 12 := by decide +kernel
theorem actual576 (r : LabelGraph.Row) (hr : r ∈ rows576) : r ∈ blockRows := by
  rw [src576] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src577 : rows577 = (r011008.drop 67).take 15 := by decide +kernel
theorem actual577 (r : LabelGraph.Row) (hr : r ∈ rows577) : r ∈ blockRows := by
  rw [src577] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src578 : rows578 = (r011008.drop 82).take 18 := by decide +kernel
theorem actual578 (r : LabelGraph.Row) (hr : r ∈ rows578) : r ∈ blockRows := by
  rw [src578] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src579 : rows579 = (r011008.drop 100).take 12 := by decide +kernel
theorem actual579 (r : LabelGraph.Row) (hr : r ∈ rows579) : r ∈ blockRows := by
  rw [src579] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src580 : rows580 = (r011008.drop 112).take 11 := by decide +kernel
theorem actual580 (r : LabelGraph.Row) (hr : r ∈ rows580) : r ∈ blockRows := by
  rw [src580] at hr
  exact chunk11008 (mem_slice rfl hr)

private theorem src581 : rows581 = (r011008.drop 123).take 5 ++ (r011136.drop 0).take 10 := by decide +kernel
theorem actual581 (r : LabelGraph.Row) (hr : r ∈ rows581) : r ∈ blockRows := by
  rw [src581] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk11008 (mem_slice rfl h)) (fun h => chunk11136 (mem_slice rfl h))

private theorem src582 : rows582 = (r011136.drop 10).take 15 := by decide +kernel
theorem actual582 (r : LabelGraph.Row) (hr : r ∈ rows582) : r ∈ blockRows := by
  rw [src582] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src583 : rows583 = (r011136.drop 25).take 11 := by decide +kernel
theorem actual583 (r : LabelGraph.Row) (hr : r ∈ rows583) : r ∈ blockRows := by
  rw [src583] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src584 : rows584 = (r011136.drop 36).take 15 := by decide +kernel
theorem actual584 (r : LabelGraph.Row) (hr : r ∈ rows584) : r ∈ blockRows := by
  rw [src584] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src585 : rows585 = (r011136.drop 51).take 18 := by decide +kernel
theorem actual585 (r : LabelGraph.Row) (hr : r ∈ rows585) : r ∈ blockRows := by
  rw [src585] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src586 : rows586 = (r011136.drop 69).take 12 := by decide +kernel
theorem actual586 (r : LabelGraph.Row) (hr : r ∈ rows586) : r ∈ blockRows := by
  rw [src586] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src587 : rows587 = (r011136.drop 81).take 15 := by decide +kernel
theorem actual587 (r : LabelGraph.Row) (hr : r ∈ rows587) : r ∈ blockRows := by
  rw [src587] at hr
  exact chunk11136 (mem_slice rfl hr)

private theorem src2914 : rows2914 = (r044544.drop 38).take 15 := by decide +kernel
theorem actual2914 (r : LabelGraph.Row) (hr : r ∈ rows2914) : r ∈ blockRows := by
  rw [src2914] at hr
  exact chunk44544 (mem_slice rfl hr)

private theorem src2915 : rows2915 = (r044544.drop 53).take 12 := by decide +kernel
theorem actual2915 (r : LabelGraph.Row) (hr : r ∈ rows2915) : r ∈ blockRows := by
  rw [src2915] at hr
  exact chunk44544 (mem_slice rfl hr)

private theorem src2916 : rows2916 = (r044544.drop 65).take 18 := by decide +kernel
theorem actual2916 (r : LabelGraph.Row) (hr : r ∈ rows2916) : r ∈ blockRows := by
  rw [src2916] at hr
  exact chunk44544 (mem_slice rfl hr)

private theorem src2917 : rows2917 = (r044544.drop 83).take 15 := by decide +kernel
theorem actual2917 (r : LabelGraph.Row) (hr : r ∈ rows2917) : r ∈ blockRows := by
  rw [src2917] at hr
  exact chunk44544 (mem_slice rfl hr)

private theorem src2918 : rows2918 = (r044544.drop 98).take 11 := by decide +kernel
theorem actual2918 (r : LabelGraph.Row) (hr : r ∈ rows2918) : r ∈ blockRows := by
  rw [src2918] at hr
  exact chunk44544 (mem_slice rfl hr)

private theorem src2919 : rows2919 = (r044544.drop 109).take 15 := by decide +kernel
theorem actual2919 (r : LabelGraph.Row) (hr : r ∈ rows2919) : r ∈ blockRows := by
  rw [src2919] at hr
  exact chunk44544 (mem_slice rfl hr)

private theorem src2920 : rows2920 = (r044544.drop 124).take 4 ++ (r044672.drop 0).take 11 := by decide +kernel
theorem actual2920 (r : LabelGraph.Row) (hr : r ∈ rows2920) : r ∈ blockRows := by
  rw [src2920] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk44544 (mem_slice rfl h)) (fun h => chunk44672 (mem_slice rfl h))

private theorem src2921 : rows2921 = (r044672.drop 11).take 11 := by decide +kernel
theorem actual2921 (r : LabelGraph.Row) (hr : r ∈ rows2921) : r ∈ blockRows := by
  rw [src2921] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2922 : rows2922 = (r044672.drop 22).take 12 := by decide +kernel
theorem actual2922 (r : LabelGraph.Row) (hr : r ∈ rows2922) : r ∈ blockRows := by
  rw [src2922] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2923 : rows2923 = (r044672.drop 34).take 18 := by decide +kernel
theorem actual2923 (r : LabelGraph.Row) (hr : r ∈ rows2923) : r ∈ blockRows := by
  rw [src2923] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2924 : rows2924 = (r044672.drop 52).take 15 := by decide +kernel
theorem actual2924 (r : LabelGraph.Row) (hr : r ∈ rows2924) : r ∈ blockRows := by
  rw [src2924] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2925 : rows2925 = (r044672.drop 67).take 12 := by decide +kernel
theorem actual2925 (r : LabelGraph.Row) (hr : r ∈ rows2925) : r ∈ blockRows := by
  rw [src2925] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2926 : rows2926 = (r044672.drop 79).take 18 := by decide +kernel
theorem actual2926 (r : LabelGraph.Row) (hr : r ∈ rows2926) : r ∈ blockRows := by
  rw [src2926] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2927 : rows2927 = (r044672.drop 97).take 15 := by decide +kernel
theorem actual2927 (r : LabelGraph.Row) (hr : r ∈ rows2927) : r ∈ blockRows := by
  rw [src2927] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2928 : rows2928 = (r044672.drop 112).take 11 := by decide +kernel
theorem actual2928 (r : LabelGraph.Row) (hr : r ∈ rows2928) : r ∈ blockRows := by
  rw [src2928] at hr
  exact chunk44672 (mem_slice rfl hr)

private theorem src2929 : rows2929 = (r044672.drop 123).take 5 ++ (r044800.drop 0).take 10 := by decide +kernel
theorem actual2929 (r : LabelGraph.Row) (hr : r ∈ rows2929) : r ∈ blockRows := by
  rw [src2929] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk44672 (mem_slice rfl h)) (fun h => chunk44800 (mem_slice rfl h))

private theorem src2930 : rows2930 = (r044800.drop 10).take 15 := by decide +kernel
theorem actual2930 (r : LabelGraph.Row) (hr : r ∈ rows2930) : r ∈ blockRows := by
  rw [src2930] at hr
  exact chunk44800 (mem_slice rfl hr)

private theorem src2931 : rows2931 = (r044800.drop 25).take 15 := by decide +kernel
theorem actual2931 (r : LabelGraph.Row) (hr : r ∈ rows2931) : r ∈ blockRows := by
  rw [src2931] at hr
  exact chunk44800 (mem_slice rfl hr)

private theorem src2932 : rows2932 = (r044800.drop 40).take 15 := by decide +kernel
theorem actual2932 (r : LabelGraph.Row) (hr : r ∈ rows2932) : r ∈ blockRows := by
  rw [src2932] at hr
  exact chunk44800 (mem_slice rfl hr)

private theorem src2933 : rows2933 = (r044800.drop 55).take 15 := by decide +kernel
theorem actual2933 (r : LabelGraph.Row) (hr : r ∈ rows2933) : r ∈ blockRows := by
  rw [src2933] at hr
  exact chunk44800 (mem_slice rfl hr)

theorem refl568 : ∀ r ∈ rows568, ∃ q ∈ rows2933, MirrorRow r q :=
  reflectRow_reached rows568 rows2933 (by decide +kernel)

theorem refl569 : ∀ r ∈ rows569, ∃ q ∈ rows2932, MirrorRow r q :=
  reflectRow_reached rows569 rows2932 (by decide +kernel)

theorem refl570 : ∀ r ∈ rows570, ∃ q ∈ rows2931, MirrorRow r q :=
  reflectRow_reached rows570 rows2931 (by decide +kernel)

theorem refl571 : ∀ r ∈ rows571, ∃ q ∈ rows2930, MirrorRow r q :=
  reflectRow_reached rows571 rows2930 (by decide +kernel)

theorem refl572 : ∀ r ∈ rows572, ∃ q ∈ rows2929, MirrorRow r q :=
  reflectRow_reached rows572 rows2929 (by decide +kernel)

theorem refl573 : ∀ r ∈ rows573, ∃ q ∈ rows2928, MirrorRow r q :=
  reflectRow_reached rows573 rows2928 (by decide +kernel)

theorem refl574 : ∀ r ∈ rows574, ∃ q ∈ rows2927, MirrorRow r q :=
  reflectRow_reached rows574 rows2927 (by decide +kernel)

theorem refl575 : ∀ r ∈ rows575, ∃ q ∈ rows2926, MirrorRow r q :=
  reflectRow_reached rows575 rows2926 (by decide +kernel)

theorem refl576 : ∀ r ∈ rows576, ∃ q ∈ rows2925, MirrorRow r q :=
  reflectRow_reached rows576 rows2925 (by decide +kernel)

theorem refl577 : ∀ r ∈ rows577, ∃ q ∈ rows2924, MirrorRow r q :=
  reflectRow_reached rows577 rows2924 (by decide +kernel)

theorem refl578 : ∀ r ∈ rows578, ∃ q ∈ rows2923, MirrorRow r q :=
  reflectRow_reached rows578 rows2923 (by decide +kernel)

theorem refl579 : ∀ r ∈ rows579, ∃ q ∈ rows2922, MirrorRow r q :=
  reflectRow_reached rows579 rows2922 (by decide +kernel)

theorem refl580 : ∀ r ∈ rows580, ∃ q ∈ rows2921, MirrorRow r q :=
  reflectRow_reached rows580 rows2921 (by decide +kernel)

theorem refl581 : ∀ r ∈ rows581, ∃ q ∈ rows2920, MirrorRow r q :=
  reflectRow_reached rows581 rows2920 (by decide +kernel)

theorem refl582 : ∀ r ∈ rows582, ∃ q ∈ rows2919, MirrorRow r q :=
  reflectRow_reached rows582 rows2919 (by decide +kernel)

theorem refl583 : ∀ r ∈ rows583, ∃ q ∈ rows2918, MirrorRow r q :=
  reflectRow_reached rows583 rows2918 (by decide +kernel)

theorem refl584 : ∀ r ∈ rows584, ∃ q ∈ rows2917, MirrorRow r q :=
  reflectRow_reached rows584 rows2917 (by decide +kernel)

theorem refl585 : ∀ r ∈ rows585, ∃ q ∈ rows2916, MirrorRow r q :=
  reflectRow_reached rows585 rows2916 (by decide +kernel)

theorem refl586 : ∀ r ∈ rows586, ∃ q ∈ rows2915, MirrorRow r q :=
  reflectRow_reached rows586 rows2915 (by decide +kernel)

theorem refl587 : ∀ r ∈ rows587, ∃ q ∈ rows2914, MirrorRow r q :=
  reflectRow_reached rows587 rows2914 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair568 : RangePair 568 569 :=
  onePair 568 (pair_covered ret_all_complete scope ranks568 linked (by decide +kernel) 568 22 (by decide)
    rows568 rows2933 actual568 actual2933 refl568 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check568))

private theorem pair569 : RangePair 569 570 :=
  onePair 569 (pair_covered ret_all_complete scope ranks569 linked (by decide +kernel) 569 22 (by decide)
    rows569 rows2932 actual569 actual2932 refl569 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check569))

private theorem pair570 : RangePair 570 571 :=
  onePair 570 (pair_covered ret_all_complete scope ranks570 linked (by decide +kernel) 570 22 (by decide)
    rows570 rows2931 actual570 actual2931 refl570 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check570))

private theorem pair571 : RangePair 571 572 :=
  onePair 571 (pair_covered ret_all_complete scope ranks571 linked (by decide +kernel) 571 22 (by decide)
    rows571 rows2930 actual571 actual2930 refl571 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check571))

private theorem pair572 : RangePair 572 573 :=
  onePair 572 (pair_covered ret_all_complete scope ranks572 linked (by decide +kernel) 572 22 (by decide)
    rows572 rows2929 actual572 actual2929 refl572 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check572))

private theorem pair573 : RangePair 573 574 :=
  onePair 573 (pair_covered ret_all_complete scope ranks573 linked (by decide +kernel) 573 22 (by decide)
    rows573 rows2928 actual573 actual2928 refl573 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check573))

private theorem pair574 : RangePair 574 575 :=
  onePair 574 (pair_covered ret_all_complete scope ranks574 linked (by decide +kernel) 574 22 (by decide)
    rows574 rows2927 actual574 actual2927 refl574 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check574))

private theorem pair575 : RangePair 575 576 :=
  onePair 575 (pair_covered ret_all_complete scope ranks575 linked (by decide +kernel) 575 22 (by decide)
    rows575 rows2926 actual575 actual2926 refl575 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check575))

private theorem pair576 : RangePair 576 577 :=
  onePair 576 (pair_covered ret_all_complete scope ranks576 linked (by decide +kernel) 576 22 (by decide)
    rows576 rows2925 actual576 actual2925 refl576 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check576))

private theorem pair577 : RangePair 577 578 :=
  onePair 577 (pair_covered ret_all_complete scope ranks577 linked (by decide +kernel) 577 22 (by decide)
    rows577 rows2924 actual577 actual2924 refl577 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check577))

private theorem pair578 : RangePair 578 579 :=
  onePair 578 (pair_covered ret_all_complete scope ranks578 linked (by decide +kernel) 578 22 (by decide)
    rows578 rows2923 actual578 actual2923 refl578 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check578))

private theorem pair579 : RangePair 579 580 :=
  onePair 579 (pair_covered ret_all_complete scope ranks579 linked (by decide +kernel) 579 22 (by decide)
    rows579 rows2922 actual579 actual2922 refl579 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check579))

private theorem pair580 : RangePair 580 581 :=
  onePair 580 (pair_covered ret_all_complete scope ranks580 linked (by decide +kernel) 580 22 (by decide)
    rows580 rows2921 actual580 actual2921 refl580 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check580))

private theorem pair581 : RangePair 581 582 :=
  onePair 581 (pair_covered ret_all_complete scope ranks581 linked (by decide +kernel) 581 22 (by decide)
    rows581 rows2920 actual581 actual2920 refl581 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check581))

private theorem pair582 : RangePair 582 583 :=
  onePair 582 (pair_covered ret_all_complete scope ranks582 linked (by decide +kernel) 582 22 (by decide)
    rows582 rows2919 actual582 actual2919 refl582 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check582))

private theorem pair583 : RangePair 583 584 :=
  onePair 583 (pair_covered ret_all_complete scope ranks583 linked (by decide +kernel) 583 22 (by decide)
    rows583 rows2918 actual583 actual2918 refl583 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check583))

private theorem pair584 : RangePair 584 585 :=
  onePair 584 (pair_covered ret_all_complete scope ranks584 linked (by decide +kernel) 584 22 (by decide)
    rows584 rows2917 actual584 actual2917 refl584 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check584))

private theorem pair585 : RangePair 585 586 :=
  onePair 585 (pair_covered ret_all_complete scope ranks585 linked (by decide +kernel) 585 22 (by decide)
    rows585 rows2916 actual585 actual2916 refl585 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check585))

private theorem pair586 : RangePair 586 587 :=
  onePair 586 (pair_covered ret_all_complete scope ranks586 linked (by decide +kernel) 586 22 (by decide)
    rows586 rows2915 actual586 actual2915 refl586 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check586))

private theorem pair587 : RangePair 587 588 :=
  onePair 587 (pair_covered ret_all_complete scope ranks587 linked (by decide +kernel) 587 22 (by decide)
    rows587 rows2914 actual587 actual2914 refl587 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check587))

theorem complete : RangePair 568 588 := 
  (joinPair (joinPair (joinPair (joinPair pair568 pair569) (joinPair pair570 (joinPair pair571 pair572))) (joinPair (joinPair pair573 pair574) (joinPair pair575 (joinPair pair576 pair577)))) (joinPair (joinPair (joinPair pair578 pair579) (joinPair pair580 (joinPair pair581 pair582))) (joinPair (joinPair pair583 pair584) (joinPair pair585 (joinPair pair586 pair587)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0568_0588
