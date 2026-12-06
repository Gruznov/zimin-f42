import Zimin.F42.BlockCatalogue.UpperBlocks.B0800_0819.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0800_0819
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk14080 {r : LabelGraph.Row} (h : r ∈ r014080) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14208 {r : LabelGraph.Row} (h : r ∈ r014208) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14336 {r : LabelGraph.Row} (h : r ∈ r014336) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk41344 {r : LabelGraph.Row} (h : r ∈ r041344) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk41472 {r : LabelGraph.Row} (h : r ∈ r041472) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk41600 {r : LabelGraph.Row} (h : r ∈ r041600) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src800 : rows800 = (r014080.drop 85).take 23 := by decide +kernel
theorem actual800 (r : LabelGraph.Row) (hr : r ∈ rows800) : r ∈ blockRows := by
  rw [src800] at hr
  exact chunk14080 (mem_slice rfl hr)

private theorem src801 : rows801 = (r014080.drop 108).take 16 := by decide +kernel
theorem actual801 (r : LabelGraph.Row) (hr : r ∈ rows801) : r ∈ blockRows := by
  rw [src801] at hr
  exact chunk14080 (mem_slice rfl hr)

private theorem src802 : rows802 = (r014080.drop 124).take 4 ++ (r014208.drop 0).take 9 := by decide +kernel
theorem actual802 (r : LabelGraph.Row) (hr : r ∈ rows802) : r ∈ blockRows := by
  rw [src802] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14080 (mem_slice rfl h)) (fun h => chunk14208 (mem_slice rfl h))

private theorem src803 : rows803 = (r014208.drop 9).take 23 := by decide +kernel
theorem actual803 (r : LabelGraph.Row) (hr : r ∈ rows803) : r ∈ blockRows := by
  rw [src803] at hr
  exact chunk14208 (mem_slice rfl hr)

private theorem src804 : rows804 = (r014208.drop 32).take 16 := by decide +kernel
theorem actual804 (r : LabelGraph.Row) (hr : r ∈ rows804) : r ∈ blockRows := by
  rw [src804] at hr
  exact chunk14208 (mem_slice rfl hr)

private theorem src805 : rows805 = (r014208.drop 48).take 15 := by decide +kernel
theorem actual805 (r : LabelGraph.Row) (hr : r ∈ rows805) : r ∈ blockRows := by
  rw [src805] at hr
  exact chunk14208 (mem_slice rfl hr)

private theorem src806 : rows806 = (r014208.drop 63).take 14 := by decide +kernel
theorem actual806 (r : LabelGraph.Row) (hr : r ∈ rows806) : r ∈ blockRows := by
  rw [src806] at hr
  exact chunk14208 (mem_slice rfl hr)

private theorem src807 : rows807 = (r014208.drop 77).take 14 := by decide +kernel
theorem actual807 (r : LabelGraph.Row) (hr : r ∈ rows807) : r ∈ blockRows := by
  rw [src807] at hr
  exact chunk14208 (mem_slice rfl hr)

private theorem src808 : rows808 = (r014208.drop 91).take 14 := by decide +kernel
theorem actual808 (r : LabelGraph.Row) (hr : r ∈ rows808) : r ∈ blockRows := by
  rw [src808] at hr
  exact chunk14208 (mem_slice rfl hr)

private theorem src809 : rows809 = (r014208.drop 105).take 14 := by decide +kernel
theorem actual809 (r : LabelGraph.Row) (hr : r ∈ rows809) : r ∈ blockRows := by
  rw [src809] at hr
  exact chunk14208 (mem_slice rfl hr)

private theorem src810 : rows810 = (r014208.drop 119).take 9 ++ (r014336.drop 0).take 2 := by decide +kernel
theorem actual810 (r : LabelGraph.Row) (hr : r ∈ rows810) : r ∈ blockRows := by
  rw [src810] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14208 (mem_slice rfl h)) (fun h => chunk14336 (mem_slice rfl h))

private theorem src811 : rows811 = (r014336.drop 2).take 14 := by decide +kernel
theorem actual811 (r : LabelGraph.Row) (hr : r ∈ rows811) : r ∈ blockRows := by
  rw [src811] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src812 : rows812 = (r014336.drop 16).take 14 := by decide +kernel
theorem actual812 (r : LabelGraph.Row) (hr : r ∈ rows812) : r ∈ blockRows := by
  rw [src812] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src813 : rows813 = (r014336.drop 30).take 14 := by decide +kernel
theorem actual813 (r : LabelGraph.Row) (hr : r ∈ rows813) : r ∈ blockRows := by
  rw [src813] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src814 : rows814 = (r014336.drop 44).take 14 := by decide +kernel
theorem actual814 (r : LabelGraph.Row) (hr : r ∈ rows814) : r ∈ blockRows := by
  rw [src814] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src815 : rows815 = (r014336.drop 58).take 13 := by decide +kernel
theorem actual815 (r : LabelGraph.Row) (hr : r ∈ rows815) : r ∈ blockRows := by
  rw [src815] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src816 : rows816 = (r014336.drop 71).take 23 := by decide +kernel
theorem actual816 (r : LabelGraph.Row) (hr : r ∈ rows816) : r ∈ blockRows := by
  rw [src816] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src817 : rows817 = (r014336.drop 94).take 16 := by decide +kernel
theorem actual817 (r : LabelGraph.Row) (hr : r ∈ rows817) : r ∈ blockRows := by
  rw [src817] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src818 : rows818 = (r014336.drop 110).take 13 := by decide +kernel
theorem actual818 (r : LabelGraph.Row) (hr : r ∈ rows818) : r ∈ blockRows := by
  rw [src818] at hr
  exact chunk14336 (mem_slice rfl hr)

private theorem src2683 : rows2683 = (r041344.drop 11).take 13 := by decide +kernel
theorem actual2683 (r : LabelGraph.Row) (hr : r ∈ rows2683) : r ∈ blockRows := by
  rw [src2683] at hr
  exact chunk41344 (mem_slice rfl hr)

private theorem src2684 : rows2684 = (r041344.drop 24).take 16 := by decide +kernel
theorem actual2684 (r : LabelGraph.Row) (hr : r ∈ rows2684) : r ∈ blockRows := by
  rw [src2684] at hr
  exact chunk41344 (mem_slice rfl hr)

private theorem src2685 : rows2685 = (r041344.drop 40).take 23 := by decide +kernel
theorem actual2685 (r : LabelGraph.Row) (hr : r ∈ rows2685) : r ∈ blockRows := by
  rw [src2685] at hr
  exact chunk41344 (mem_slice rfl hr)

private theorem src2686 : rows2686 = (r041344.drop 63).take 13 := by decide +kernel
theorem actual2686 (r : LabelGraph.Row) (hr : r ∈ rows2686) : r ∈ blockRows := by
  rw [src2686] at hr
  exact chunk41344 (mem_slice rfl hr)

private theorem src2687 : rows2687 = (r041344.drop 76).take 14 := by decide +kernel
theorem actual2687 (r : LabelGraph.Row) (hr : r ∈ rows2687) : r ∈ blockRows := by
  rw [src2687] at hr
  exact chunk41344 (mem_slice rfl hr)

private theorem src2688 : rows2688 = (r041344.drop 90).take 14 := by decide +kernel
theorem actual2688 (r : LabelGraph.Row) (hr : r ∈ rows2688) : r ∈ blockRows := by
  rw [src2688] at hr
  exact chunk41344 (mem_slice rfl hr)

private theorem src2689 : rows2689 = (r041344.drop 104).take 14 := by decide +kernel
theorem actual2689 (r : LabelGraph.Row) (hr : r ∈ rows2689) : r ∈ blockRows := by
  rw [src2689] at hr
  exact chunk41344 (mem_slice rfl hr)

private theorem src2690 : rows2690 = (r041344.drop 118).take 10 ++ (r041472.drop 0).take 4 := by decide +kernel
theorem actual2690 (r : LabelGraph.Row) (hr : r ∈ rows2690) : r ∈ blockRows := by
  rw [src2690] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk41344 (mem_slice rfl h)) (fun h => chunk41472 (mem_slice rfl h))

private theorem src2691 : rows2691 = (r041472.drop 4).take 11 := by decide +kernel
theorem actual2691 (r : LabelGraph.Row) (hr : r ∈ rows2691) : r ∈ blockRows := by
  rw [src2691] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2692 : rows2692 = (r041472.drop 15).take 14 := by decide +kernel
theorem actual2692 (r : LabelGraph.Row) (hr : r ∈ rows2692) : r ∈ blockRows := by
  rw [src2692] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2693 : rows2693 = (r041472.drop 29).take 14 := by decide +kernel
theorem actual2693 (r : LabelGraph.Row) (hr : r ∈ rows2693) : r ∈ blockRows := by
  rw [src2693] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2694 : rows2694 = (r041472.drop 43).take 14 := by decide +kernel
theorem actual2694 (r : LabelGraph.Row) (hr : r ∈ rows2694) : r ∈ blockRows := by
  rw [src2694] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2695 : rows2695 = (r041472.drop 57).take 14 := by decide +kernel
theorem actual2695 (r : LabelGraph.Row) (hr : r ∈ rows2695) : r ∈ blockRows := by
  rw [src2695] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2696 : rows2696 = (r041472.drop 71).take 15 := by decide +kernel
theorem actual2696 (r : LabelGraph.Row) (hr : r ∈ rows2696) : r ∈ blockRows := by
  rw [src2696] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2697 : rows2697 = (r041472.drop 86).take 16 := by decide +kernel
theorem actual2697 (r : LabelGraph.Row) (hr : r ∈ rows2697) : r ∈ blockRows := by
  rw [src2697] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2698 : rows2698 = (r041472.drop 102).take 23 := by decide +kernel
theorem actual2698 (r : LabelGraph.Row) (hr : r ∈ rows2698) : r ∈ blockRows := by
  rw [src2698] at hr
  exact chunk41472 (mem_slice rfl hr)

private theorem src2699 : rows2699 = (r041472.drop 125).take 3 ++ (r041600.drop 0).take 10 := by decide +kernel
theorem actual2699 (r : LabelGraph.Row) (hr : r ∈ rows2699) : r ∈ blockRows := by
  rw [src2699] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk41472 (mem_slice rfl h)) (fun h => chunk41600 (mem_slice rfl h))

private theorem src2700 : rows2700 = (r041600.drop 10).take 16 := by decide +kernel
theorem actual2700 (r : LabelGraph.Row) (hr : r ∈ rows2700) : r ∈ blockRows := by
  rw [src2700] at hr
  exact chunk41600 (mem_slice rfl hr)

private theorem src2701 : rows2701 = (r041600.drop 26).take 23 := by decide +kernel
theorem actual2701 (r : LabelGraph.Row) (hr : r ∈ rows2701) : r ∈ blockRows := by
  rw [src2701] at hr
  exact chunk41600 (mem_slice rfl hr)

theorem refl800 : ∀ r ∈ rows800, ∃ q ∈ rows2701, MirrorRow r q :=
  reflectRow_reached rows800 rows2701 (by decide +kernel)

theorem refl801 : ∀ r ∈ rows801, ∃ q ∈ rows2700, MirrorRow r q :=
  reflectRow_reached rows801 rows2700 (by decide +kernel)

theorem refl802 : ∀ r ∈ rows802, ∃ q ∈ rows2699, MirrorRow r q :=
  reflectRow_reached rows802 rows2699 (by decide +kernel)

theorem refl803 : ∀ r ∈ rows803, ∃ q ∈ rows2698, MirrorRow r q :=
  reflectRow_reached rows803 rows2698 (by decide +kernel)

theorem refl804 : ∀ r ∈ rows804, ∃ q ∈ rows2697, MirrorRow r q :=
  reflectRow_reached rows804 rows2697 (by decide +kernel)

theorem refl805 : ∀ r ∈ rows805, ∃ q ∈ rows2696, MirrorRow r q :=
  reflectRow_reached rows805 rows2696 (by decide +kernel)

theorem refl806 : ∀ r ∈ rows806, ∃ q ∈ rows2695, MirrorRow r q :=
  reflectRow_reached rows806 rows2695 (by decide +kernel)

theorem refl807 : ∀ r ∈ rows807, ∃ q ∈ rows2694, MirrorRow r q :=
  reflectRow_reached rows807 rows2694 (by decide +kernel)

theorem refl808 : ∀ r ∈ rows808, ∃ q ∈ rows2693, MirrorRow r q :=
  reflectRow_reached rows808 rows2693 (by decide +kernel)

theorem refl809 : ∀ r ∈ rows809, ∃ q ∈ rows2692, MirrorRow r q :=
  reflectRow_reached rows809 rows2692 (by decide +kernel)

theorem refl810 : ∀ r ∈ rows810, ∃ q ∈ rows2691, MirrorRow r q :=
  reflectRow_reached rows810 rows2691 (by decide +kernel)

theorem refl811 : ∀ r ∈ rows811, ∃ q ∈ rows2690, MirrorRow r q :=
  reflectRow_reached rows811 rows2690 (by decide +kernel)

theorem refl812 : ∀ r ∈ rows812, ∃ q ∈ rows2689, MirrorRow r q :=
  reflectRow_reached rows812 rows2689 (by decide +kernel)

theorem refl813 : ∀ r ∈ rows813, ∃ q ∈ rows2688, MirrorRow r q :=
  reflectRow_reached rows813 rows2688 (by decide +kernel)

theorem refl814 : ∀ r ∈ rows814, ∃ q ∈ rows2687, MirrorRow r q :=
  reflectRow_reached rows814 rows2687 (by decide +kernel)

theorem refl815 : ∀ r ∈ rows815, ∃ q ∈ rows2686, MirrorRow r q :=
  reflectRow_reached rows815 rows2686 (by decide +kernel)

theorem refl816 : ∀ r ∈ rows816, ∃ q ∈ rows2685, MirrorRow r q :=
  reflectRow_reached rows816 rows2685 (by decide +kernel)

theorem refl817 : ∀ r ∈ rows817, ∃ q ∈ rows2684, MirrorRow r q :=
  reflectRow_reached rows817 rows2684 (by decide +kernel)

theorem refl818 : ∀ r ∈ rows818, ∃ q ∈ rows2683, MirrorRow r q :=
  reflectRow_reached rows818 rows2683 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair800 : RangePair 800 801 :=
  onePair 800 (pair_covered ret_all_complete scope ranks800 linked (by decide +kernel) 800 22 (by decide)
    rows800 rows2701 actual800 actual2701 refl800 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check800))

private theorem pair801 : RangePair 801 802 :=
  onePair 801 (pair_covered ret_all_complete scope ranks801 linked (by decide +kernel) 801 22 (by decide)
    rows801 rows2700 actual801 actual2700 refl801 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check801))

private theorem pair802 : RangePair 802 803 :=
  onePair 802 (pair_covered ret_all_complete scope ranks802 linked (by decide +kernel) 802 22 (by decide)
    rows802 rows2699 actual802 actual2699 refl802 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check802))

private theorem pair803 : RangePair 803 804 :=
  onePair 803 (pair_covered ret_all_complete scope ranks803 linked (by decide +kernel) 803 22 (by decide)
    rows803 rows2698 actual803 actual2698 refl803 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check803))

private theorem pair804 : RangePair 804 805 :=
  onePair 804 (pair_covered ret_all_complete scope ranks804 linked (by decide +kernel) 804 22 (by decide)
    rows804 rows2697 actual804 actual2697 refl804 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check804))

private theorem pair805 : RangePair 805 806 :=
  onePair 805 (pair_covered ret_all_complete scope ranks805 linked (by decide +kernel) 805 22 (by decide)
    rows805 rows2696 actual805 actual2696 refl805 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check805))

private theorem pair806 : RangePair 806 807 :=
  onePair 806 (pair_covered ret_all_complete scope ranks806 linked (by decide +kernel) 806 22 (by decide)
    rows806 rows2695 actual806 actual2695 refl806 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check806))

private theorem pair807 : RangePair 807 808 :=
  onePair 807 (pair_covered ret_all_complete scope ranks807 linked (by decide +kernel) 807 22 (by decide)
    rows807 rows2694 actual807 actual2694 refl807 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check807))

private theorem pair808 : RangePair 808 809 :=
  onePair 808 (pair_covered ret_all_complete scope ranks808 linked (by decide +kernel) 808 22 (by decide)
    rows808 rows2693 actual808 actual2693 refl808 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check808))

private theorem pair809 : RangePair 809 810 :=
  onePair 809 (pair_covered ret_all_complete scope ranks809 linked (by decide +kernel) 809 22 (by decide)
    rows809 rows2692 actual809 actual2692 refl809 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check809))

private theorem pair810 : RangePair 810 811 :=
  onePair 810 (pair_covered ret_all_complete scope ranks810 linked (by decide +kernel) 810 22 (by decide)
    rows810 rows2691 actual810 actual2691 refl810 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check810))

private theorem pair811 : RangePair 811 812 :=
  onePair 811 (pair_covered ret_all_complete scope ranks811 linked (by decide +kernel) 811 22 (by decide)
    rows811 rows2690 actual811 actual2690 refl811 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check811))

private theorem pair812 : RangePair 812 813 :=
  onePair 812 (pair_covered ret_all_complete scope ranks812 linked (by decide +kernel) 812 22 (by decide)
    rows812 rows2689 actual812 actual2689 refl812 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check812))

private theorem pair813 : RangePair 813 814 :=
  onePair 813 (pair_covered ret_all_complete scope ranks813 linked (by decide +kernel) 813 22 (by decide)
    rows813 rows2688 actual813 actual2688 refl813 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check813))

private theorem pair814 : RangePair 814 815 :=
  onePair 814 (pair_covered ret_all_complete scope ranks814 linked (by decide +kernel) 814 22 (by decide)
    rows814 rows2687 actual814 actual2687 refl814 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check814))

private theorem pair815 : RangePair 815 816 :=
  onePair 815 (pair_covered ret_all_complete scope ranks815 linked (by decide +kernel) 815 22 (by decide)
    rows815 rows2686 actual815 actual2686 refl815 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check815))

private theorem pair816 : RangePair 816 817 :=
  onePair 816 (pair_covered ret_all_complete scope ranks816 linked (by decide +kernel) 816 22 (by decide)
    rows816 rows2685 actual816 actual2685 refl816 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check816))

private theorem pair817 : RangePair 817 818 :=
  onePair 817 (pair_covered ret_all_complete scope ranks817 linked (by decide +kernel) 817 22 (by decide)
    rows817 rows2684 actual817 actual2684 refl817 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check817))

private theorem pair818 : RangePair 818 819 :=
  onePair 818 (pair_covered ret_all_complete scope ranks818 linked (by decide +kernel) 818 22 (by decide)
    rows818 rows2683 actual818 actual2683 refl818 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check818))

theorem complete : RangePair 800 819 := 
  (joinPair (joinPair (joinPair (joinPair pair800 pair801) (joinPair pair802 pair803)) (joinPair (joinPair pair804 pair805) (joinPair pair806 (joinPair pair807 pair808)))) (joinPair (joinPair (joinPair pair809 pair810) (joinPair pair811 (joinPair pair812 pair813))) (joinPair (joinPair pair814 pair815) (joinPair pair816 (joinPair pair817 pair818)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0800_0819
