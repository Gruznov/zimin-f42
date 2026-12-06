import Zimin.F42.BlockCatalogue.UpperBlocks.B0688_0702.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0688_0702
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk12672 {r : LabelGraph.Row} (h : r ∈ r012672) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk12800 {r : LabelGraph.Row} (h : r ∈ r012800) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk12928 {r : LabelGraph.Row} (h : r ∈ r012928) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk42752 {r : LabelGraph.Row} (h : r ∈ r042752) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk42880 {r : LabelGraph.Row} (h : r ∈ r042880) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43008 {r : LabelGraph.Row} (h : r ∈ r043008) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src688 : rows688 = (r012672.drop 24).take 21 := by decide +kernel
theorem actual688 (r : LabelGraph.Row) (hr : r ∈ rows688) : r ∈ blockRows := by
  rw [src688] at hr
  exact chunk12672 (mem_slice rfl hr)

private theorem src689 : rows689 = (r012672.drop 45).take 21 := by decide +kernel
theorem actual689 (r : LabelGraph.Row) (hr : r ∈ rows689) : r ∈ blockRows := by
  rw [src689] at hr
  exact chunk12672 (mem_slice rfl hr)

private theorem src690 : rows690 = (r012672.drop 66).take 21 := by decide +kernel
theorem actual690 (r : LabelGraph.Row) (hr : r ∈ rows690) : r ∈ blockRows := by
  rw [src690] at hr
  exact chunk12672 (mem_slice rfl hr)

private theorem src691 : rows691 = (r012672.drop 87).take 21 := by decide +kernel
theorem actual691 (r : LabelGraph.Row) (hr : r ∈ rows691) : r ∈ blockRows := by
  rw [src691] at hr
  exact chunk12672 (mem_slice rfl hr)

private theorem src692 : rows692 = (r012672.drop 108).take 13 := by decide +kernel
theorem actual692 (r : LabelGraph.Row) (hr : r ∈ rows692) : r ∈ blockRows := by
  rw [src692] at hr
  exact chunk12672 (mem_slice rfl hr)

private theorem src693 : rows693 = (r012672.drop 121).take 7 ++ (r012800.drop 0).take 14 := by decide +kernel
theorem actual693 (r : LabelGraph.Row) (hr : r ∈ rows693) : r ∈ blockRows := by
  rw [src693] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk12672 (mem_slice rfl h)) (fun h => chunk12800 (mem_slice rfl h))

private theorem src694 : rows694 = (r012800.drop 14).take 21 := by decide +kernel
theorem actual694 (r : LabelGraph.Row) (hr : r ∈ rows694) : r ∈ blockRows := by
  rw [src694] at hr
  exact chunk12800 (mem_slice rfl hr)

private theorem src695 : rows695 = (r012800.drop 35).take 21 := by decide +kernel
theorem actual695 (r : LabelGraph.Row) (hr : r ∈ rows695) : r ∈ blockRows := by
  rw [src695] at hr
  exact chunk12800 (mem_slice rfl hr)

private theorem src696 : rows696 = (r012800.drop 56).take 21 := by decide +kernel
theorem actual696 (r : LabelGraph.Row) (hr : r ∈ rows696) : r ∈ blockRows := by
  rw [src696] at hr
  exact chunk12800 (mem_slice rfl hr)

private theorem src697 : rows697 = (r012800.drop 77).take 12 := by decide +kernel
theorem actual697 (r : LabelGraph.Row) (hr : r ∈ rows697) : r ∈ blockRows := by
  rw [src697] at hr
  exact chunk12800 (mem_slice rfl hr)

private theorem src698 : rows698 = (r012800.drop 89).take 10 := by decide +kernel
theorem actual698 (r : LabelGraph.Row) (hr : r ∈ rows698) : r ∈ blockRows := by
  rw [src698] at hr
  exact chunk12800 (mem_slice rfl hr)

private theorem src699 : rows699 = (r012800.drop 99).take 15 := by decide +kernel
theorem actual699 (r : LabelGraph.Row) (hr : r ∈ rows699) : r ∈ blockRows := by
  rw [src699] at hr
  exact chunk12800 (mem_slice rfl hr)

private theorem src700 : rows700 = (r012800.drop 114).take 14 ++ (r012928.drop 0).take 1 := by decide +kernel
theorem actual700 (r : LabelGraph.Row) (hr : r ∈ rows700) : r ∈ blockRows := by
  rw [src700] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk12800 (mem_slice rfl h)) (fun h => chunk12928 (mem_slice rfl h))

private theorem src701 : rows701 = (r012928.drop 1).take 15 := by decide +kernel
theorem actual701 (r : LabelGraph.Row) (hr : r ∈ rows701) : r ∈ blockRows := by
  rw [src701] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src2800 : rows2800 = (r042752.drop 118).take 10 ++ (r042880.drop 0).take 5 := by decide +kernel
theorem actual2800 (r : LabelGraph.Row) (hr : r ∈ rows2800) : r ∈ blockRows := by
  rw [src2800] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk42752 (mem_slice rfl h)) (fun h => chunk42880 (mem_slice rfl h))

private theorem src2801 : rows2801 = (r042880.drop 5).take 15 := by decide +kernel
theorem actual2801 (r : LabelGraph.Row) (hr : r ∈ rows2801) : r ∈ blockRows := by
  rw [src2801] at hr
  exact chunk42880 (mem_slice rfl hr)

private theorem src2802 : rows2802 = (r042880.drop 20).take 15 := by decide +kernel
theorem actual2802 (r : LabelGraph.Row) (hr : r ∈ rows2802) : r ∈ blockRows := by
  rw [src2802] at hr
  exact chunk42880 (mem_slice rfl hr)

private theorem src2803 : rows2803 = (r042880.drop 35).take 10 := by decide +kernel
theorem actual2803 (r : LabelGraph.Row) (hr : r ∈ rows2803) : r ∈ blockRows := by
  rw [src2803] at hr
  exact chunk42880 (mem_slice rfl hr)

private theorem src2804 : rows2804 = (r042880.drop 45).take 12 := by decide +kernel
theorem actual2804 (r : LabelGraph.Row) (hr : r ∈ rows2804) : r ∈ blockRows := by
  rw [src2804] at hr
  exact chunk42880 (mem_slice rfl hr)

private theorem src2805 : rows2805 = (r042880.drop 57).take 21 := by decide +kernel
theorem actual2805 (r : LabelGraph.Row) (hr : r ∈ rows2805) : r ∈ blockRows := by
  rw [src2805] at hr
  exact chunk42880 (mem_slice rfl hr)

private theorem src2806 : rows2806 = (r042880.drop 78).take 21 := by decide +kernel
theorem actual2806 (r : LabelGraph.Row) (hr : r ∈ rows2806) : r ∈ blockRows := by
  rw [src2806] at hr
  exact chunk42880 (mem_slice rfl hr)

private theorem src2807 : rows2807 = (r042880.drop 99).take 21 := by decide +kernel
theorem actual2807 (r : LabelGraph.Row) (hr : r ∈ rows2807) : r ∈ blockRows := by
  rw [src2807] at hr
  exact chunk42880 (mem_slice rfl hr)

private theorem src2808 : rows2808 = (r042880.drop 120).take 8 ++ (r043008.drop 0).take 13 := by decide +kernel
theorem actual2808 (r : LabelGraph.Row) (hr : r ∈ rows2808) : r ∈ blockRows := by
  rw [src2808] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk42880 (mem_slice rfl h)) (fun h => chunk43008 (mem_slice rfl h))

private theorem src2809 : rows2809 = (r043008.drop 13).take 13 := by decide +kernel
theorem actual2809 (r : LabelGraph.Row) (hr : r ∈ rows2809) : r ∈ blockRows := by
  rw [src2809] at hr
  exact chunk43008 (mem_slice rfl hr)

private theorem src2810 : rows2810 = (r043008.drop 26).take 21 := by decide +kernel
theorem actual2810 (r : LabelGraph.Row) (hr : r ∈ rows2810) : r ∈ blockRows := by
  rw [src2810] at hr
  exact chunk43008 (mem_slice rfl hr)

private theorem src2811 : rows2811 = (r043008.drop 47).take 21 := by decide +kernel
theorem actual2811 (r : LabelGraph.Row) (hr : r ∈ rows2811) : r ∈ blockRows := by
  rw [src2811] at hr
  exact chunk43008 (mem_slice rfl hr)

private theorem src2812 : rows2812 = (r043008.drop 68).take 21 := by decide +kernel
theorem actual2812 (r : LabelGraph.Row) (hr : r ∈ rows2812) : r ∈ blockRows := by
  rw [src2812] at hr
  exact chunk43008 (mem_slice rfl hr)

private theorem src2813 : rows2813 = (r043008.drop 89).take 21 := by decide +kernel
theorem actual2813 (r : LabelGraph.Row) (hr : r ∈ rows2813) : r ∈ blockRows := by
  rw [src2813] at hr
  exact chunk43008 (mem_slice rfl hr)

theorem refl688 : ∀ r ∈ rows688, ∃ q ∈ rows2813, MirrorRow r q :=
  reflectRow_reached rows688 rows2813 (by decide +kernel)

theorem refl689 : ∀ r ∈ rows689, ∃ q ∈ rows2812, MirrorRow r q :=
  reflectRow_reached rows689 rows2812 (by decide +kernel)

theorem refl690 : ∀ r ∈ rows690, ∃ q ∈ rows2811, MirrorRow r q :=
  reflectRow_reached rows690 rows2811 (by decide +kernel)

theorem refl691 : ∀ r ∈ rows691, ∃ q ∈ rows2810, MirrorRow r q :=
  reflectRow_reached rows691 rows2810 (by decide +kernel)

theorem refl692 : ∀ r ∈ rows692, ∃ q ∈ rows2809, MirrorRow r q :=
  reflectRow_reached rows692 rows2809 (by decide +kernel)

theorem refl693 : ∀ r ∈ rows693, ∃ q ∈ rows2808, MirrorRow r q :=
  reflectRow_reached rows693 rows2808 (by decide +kernel)

theorem refl694 : ∀ r ∈ rows694, ∃ q ∈ rows2807, MirrorRow r q :=
  reflectRow_reached rows694 rows2807 (by decide +kernel)

theorem refl695 : ∀ r ∈ rows695, ∃ q ∈ rows2806, MirrorRow r q :=
  reflectRow_reached rows695 rows2806 (by decide +kernel)

theorem refl696 : ∀ r ∈ rows696, ∃ q ∈ rows2805, MirrorRow r q :=
  reflectRow_reached rows696 rows2805 (by decide +kernel)

theorem refl697 : ∀ r ∈ rows697, ∃ q ∈ rows2804, MirrorRow r q :=
  reflectRow_reached rows697 rows2804 (by decide +kernel)

theorem refl698 : ∀ r ∈ rows698, ∃ q ∈ rows2803, MirrorRow r q :=
  reflectRow_reached rows698 rows2803 (by decide +kernel)

theorem refl699 : ∀ r ∈ rows699, ∃ q ∈ rows2802, MirrorRow r q :=
  reflectRow_reached rows699 rows2802 (by decide +kernel)

theorem refl700 : ∀ r ∈ rows700, ∃ q ∈ rows2801, MirrorRow r q :=
  reflectRow_reached rows700 rows2801 (by decide +kernel)

theorem refl701 : ∀ r ∈ rows701, ∃ q ∈ rows2800, MirrorRow r q :=
  reflectRow_reached rows701 rows2800 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair688 : RangePair 688 689 :=
  onePair 688 (pair_covered ret_all_complete scope ranks688 linked (by decide +kernel) 688 22 (by decide)
    rows688 rows2813 actual688 actual2813 refl688 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check688))

private theorem pair689 : RangePair 689 690 :=
  onePair 689 (pair_covered ret_all_complete scope ranks689 linked (by decide +kernel) 689 22 (by decide)
    rows689 rows2812 actual689 actual2812 refl689 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check689))

private theorem pair690 : RangePair 690 691 :=
  onePair 690 (pair_covered ret_all_complete scope ranks690 linked (by decide +kernel) 690 22 (by decide)
    rows690 rows2811 actual690 actual2811 refl690 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check690))

private theorem pair691 : RangePair 691 692 :=
  onePair 691 (pair_covered ret_all_complete scope ranks691 linked (by decide +kernel) 691 22 (by decide)
    rows691 rows2810 actual691 actual2810 refl691 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check691))

private theorem pair692 : RangePair 692 693 :=
  onePair 692 (pair_covered ret_all_complete scope ranks692 linked (by decide +kernel) 692 22 (by decide)
    rows692 rows2809 actual692 actual2809 refl692 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check692))

private theorem pair693 : RangePair 693 694 :=
  onePair 693 (pair_covered ret_all_complete scope ranks693 linked (by decide +kernel) 693 22 (by decide)
    rows693 rows2808 actual693 actual2808 refl693 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check693))

private theorem pair694 : RangePair 694 695 :=
  onePair 694 (pair_covered ret_all_complete scope ranks694 linked (by decide +kernel) 694 22 (by decide)
    rows694 rows2807 actual694 actual2807 refl694 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check694))

private theorem pair695 : RangePair 695 696 :=
  onePair 695 (pair_covered ret_all_complete scope ranks695 linked (by decide +kernel) 695 22 (by decide)
    rows695 rows2806 actual695 actual2806 refl695 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check695))

private theorem pair696 : RangePair 696 697 :=
  onePair 696 (pair_covered ret_all_complete scope ranks696 linked (by decide +kernel) 696 22 (by decide)
    rows696 rows2805 actual696 actual2805 refl696 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check696))

private theorem pair697 : RangePair 697 698 :=
  onePair 697 (pair_covered ret_all_complete scope ranks697 linked (by decide +kernel) 697 22 (by decide)
    rows697 rows2804 actual697 actual2804 refl697 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check697))

private theorem pair698 : RangePair 698 699 :=
  onePair 698 (pair_covered ret_all_complete scope ranks698 linked (by decide +kernel) 698 22 (by decide)
    rows698 rows2803 actual698 actual2803 refl698 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check698))

private theorem pair699 : RangePair 699 700 :=
  onePair 699 (pair_covered ret_all_complete scope ranks699 linked (by decide +kernel) 699 22 (by decide)
    rows699 rows2802 actual699 actual2802 refl699 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check699))

private theorem pair700 : RangePair 700 701 :=
  onePair 700 (pair_covered ret_all_complete scope ranks700 linked (by decide +kernel) 700 22 (by decide)
    rows700 rows2801 actual700 actual2801 refl700 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check700))

private theorem pair701 : RangePair 701 702 :=
  onePair 701 (pair_covered ret_all_complete scope ranks701 linked (by decide +kernel) 701 22 (by decide)
    rows701 rows2800 actual701 actual2800 refl701 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check701))

theorem complete : RangePair 688 702 := 
  (joinPair (joinPair (joinPair pair688 (joinPair pair689 pair690)) (joinPair (joinPair pair691 pair692) (joinPair pair693 pair694))) (joinPair (joinPair pair695 (joinPair pair696 pair697)) (joinPair (joinPair pair698 pair699) (joinPair pair700 pair701))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0688_0702
