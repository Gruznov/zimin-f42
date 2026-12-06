import Zimin.F42.BlockCatalogue.UpperBlocks.B0780_0800.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0780_0800
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk13824 {r : LabelGraph.Row} (h : r ∈ r013824) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk13952 {r : LabelGraph.Row} (h : r ∈ r013952) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14080 {r : LabelGraph.Row} (h : r ∈ r014080) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk41600 {r : LabelGraph.Row} (h : r ∈ r041600) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk41728 {r : LabelGraph.Row} (h : r ∈ r041728) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk41856 {r : LabelGraph.Row} (h : r ∈ r041856) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src780 : rows780 = (r013824.drop 42).take 14 := by decide +kernel
theorem actual780 (r : LabelGraph.Row) (hr : r ∈ rows780) : r ∈ blockRows := by
  rw [src780] at hr
  exact chunk13824 (mem_slice rfl hr)

private theorem src781 : rows781 = (r013824.drop 56).take 14 := by decide +kernel
theorem actual781 (r : LabelGraph.Row) (hr : r ∈ rows781) : r ∈ blockRows := by
  rw [src781] at hr
  exact chunk13824 (mem_slice rfl hr)

private theorem src782 : rows782 = (r013824.drop 70).take 14 := by decide +kernel
theorem actual782 (r : LabelGraph.Row) (hr : r ∈ rows782) : r ∈ blockRows := by
  rw [src782] at hr
  exact chunk13824 (mem_slice rfl hr)

private theorem src783 : rows783 = (r013824.drop 84).take 14 := by decide +kernel
theorem actual783 (r : LabelGraph.Row) (hr : r ∈ rows783) : r ∈ blockRows := by
  rw [src783] at hr
  exact chunk13824 (mem_slice rfl hr)

private theorem src784 : rows784 = (r013824.drop 98).take 14 := by decide +kernel
theorem actual784 (r : LabelGraph.Row) (hr : r ∈ rows784) : r ∈ blockRows := by
  rw [src784] at hr
  exact chunk13824 (mem_slice rfl hr)

private theorem src785 : rows785 = (r013824.drop 112).take 14 := by decide +kernel
theorem actual785 (r : LabelGraph.Row) (hr : r ∈ rows785) : r ∈ blockRows := by
  rw [src785] at hr
  exact chunk13824 (mem_slice rfl hr)

private theorem src786 : rows786 = (r013824.drop 126).take 2 ++ (r013952.drop 0).take 12 := by decide +kernel
theorem actual786 (r : LabelGraph.Row) (hr : r ∈ rows786) : r ∈ blockRows := by
  rw [src786] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk13824 (mem_slice rfl h)) (fun h => chunk13952 (mem_slice rfl h))

private theorem src787 : rows787 = (r013952.drop 12).take 14 := by decide +kernel
theorem actual787 (r : LabelGraph.Row) (hr : r ∈ rows787) : r ∈ blockRows := by
  rw [src787] at hr
  exact chunk13952 (mem_slice rfl hr)

private theorem src788 : rows788 = (r013952.drop 26).take 14 := by decide +kernel
theorem actual788 (r : LabelGraph.Row) (hr : r ∈ rows788) : r ∈ blockRows := by
  rw [src788] at hr
  exact chunk13952 (mem_slice rfl hr)

private theorem src789 : rows789 = (r013952.drop 40).take 14 := by decide +kernel
theorem actual789 (r : LabelGraph.Row) (hr : r ∈ rows789) : r ∈ blockRows := by
  rw [src789] at hr
  exact chunk13952 (mem_slice rfl hr)

private theorem src790 : rows790 = (r013952.drop 54).take 14 := by decide +kernel
theorem actual790 (r : LabelGraph.Row) (hr : r ∈ rows790) : r ∈ blockRows := by
  rw [src790] at hr
  exact chunk13952 (mem_slice rfl hr)

private theorem src791 : rows791 = (r013952.drop 68).take 14 := by decide +kernel
theorem actual791 (r : LabelGraph.Row) (hr : r ∈ rows791) : r ∈ blockRows := by
  rw [src791] at hr
  exact chunk13952 (mem_slice rfl hr)

private theorem src792 : rows792 = (r013952.drop 82).take 14 := by decide +kernel
theorem actual792 (r : LabelGraph.Row) (hr : r ∈ rows792) : r ∈ blockRows := by
  rw [src792] at hr
  exact chunk13952 (mem_slice rfl hr)

private theorem src793 : rows793 = (r013952.drop 96).take 13 := by decide +kernel
theorem actual793 (r : LabelGraph.Row) (hr : r ∈ rows793) : r ∈ blockRows := by
  rw [src793] at hr
  exact chunk13952 (mem_slice rfl hr)

private theorem src794 : rows794 = (r013952.drop 109).take 19 ++ (r014080.drop 0).take 4 := by decide +kernel
theorem actual794 (r : LabelGraph.Row) (hr : r ∈ rows794) : r ∈ blockRows := by
  rw [src794] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk13952 (mem_slice rfl h)) (fun h => chunk14080 (mem_slice rfl h))

private theorem src795 : rows795 = (r014080.drop 4).take 16 := by decide +kernel
theorem actual795 (r : LabelGraph.Row) (hr : r ∈ rows795) : r ∈ blockRows := by
  rw [src795] at hr
  exact chunk14080 (mem_slice rfl hr)

private theorem src796 : rows796 = (r014080.drop 20).take 13 := by decide +kernel
theorem actual796 (r : LabelGraph.Row) (hr : r ∈ rows796) : r ∈ blockRows := by
  rw [src796] at hr
  exact chunk14080 (mem_slice rfl hr)

private theorem src797 : rows797 = (r014080.drop 33).take 23 := by decide +kernel
theorem actual797 (r : LabelGraph.Row) (hr : r ∈ rows797) : r ∈ blockRows := by
  rw [src797] at hr
  exact chunk14080 (mem_slice rfl hr)

private theorem src798 : rows798 = (r014080.drop 56).take 16 := by decide +kernel
theorem actual798 (r : LabelGraph.Row) (hr : r ∈ rows798) : r ∈ blockRows := by
  rw [src798] at hr
  exact chunk14080 (mem_slice rfl hr)

private theorem src799 : rows799 = (r014080.drop 72).take 13 := by decide +kernel
theorem actual799 (r : LabelGraph.Row) (hr : r ∈ rows799) : r ∈ blockRows := by
  rw [src799] at hr
  exact chunk14080 (mem_slice rfl hr)

private theorem src2702 : rows2702 = (r041600.drop 49).take 13 := by decide +kernel
theorem actual2702 (r : LabelGraph.Row) (hr : r ∈ rows2702) : r ∈ blockRows := by
  rw [src2702] at hr
  exact chunk41600 (mem_slice rfl hr)

private theorem src2703 : rows2703 = (r041600.drop 62).take 16 := by decide +kernel
theorem actual2703 (r : LabelGraph.Row) (hr : r ∈ rows2703) : r ∈ blockRows := by
  rw [src2703] at hr
  exact chunk41600 (mem_slice rfl hr)

private theorem src2704 : rows2704 = (r041600.drop 78).take 23 := by decide +kernel
theorem actual2704 (r : LabelGraph.Row) (hr : r ∈ rows2704) : r ∈ blockRows := by
  rw [src2704] at hr
  exact chunk41600 (mem_slice rfl hr)

private theorem src2705 : rows2705 = (r041600.drop 101).take 13 := by decide +kernel
theorem actual2705 (r : LabelGraph.Row) (hr : r ∈ rows2705) : r ∈ blockRows := by
  rw [src2705] at hr
  exact chunk41600 (mem_slice rfl hr)

private theorem src2706 : rows2706 = (r041600.drop 114).take 14 ++ (r041728.drop 0).take 2 := by decide +kernel
theorem actual2706 (r : LabelGraph.Row) (hr : r ∈ rows2706) : r ∈ blockRows := by
  rw [src2706] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk41600 (mem_slice rfl h)) (fun h => chunk41728 (mem_slice rfl h))

private theorem src2707 : rows2707 = (r041728.drop 2).take 23 := by decide +kernel
theorem actual2707 (r : LabelGraph.Row) (hr : r ∈ rows2707) : r ∈ blockRows := by
  rw [src2707] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2708 : rows2708 = (r041728.drop 25).take 13 := by decide +kernel
theorem actual2708 (r : LabelGraph.Row) (hr : r ∈ rows2708) : r ∈ blockRows := by
  rw [src2708] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2709 : rows2709 = (r041728.drop 38).take 14 := by decide +kernel
theorem actual2709 (r : LabelGraph.Row) (hr : r ∈ rows2709) : r ∈ blockRows := by
  rw [src2709] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2710 : rows2710 = (r041728.drop 52).take 14 := by decide +kernel
theorem actual2710 (r : LabelGraph.Row) (hr : r ∈ rows2710) : r ∈ blockRows := by
  rw [src2710] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2711 : rows2711 = (r041728.drop 66).take 14 := by decide +kernel
theorem actual2711 (r : LabelGraph.Row) (hr : r ∈ rows2711) : r ∈ blockRows := by
  rw [src2711] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2712 : rows2712 = (r041728.drop 80).take 14 := by decide +kernel
theorem actual2712 (r : LabelGraph.Row) (hr : r ∈ rows2712) : r ∈ blockRows := by
  rw [src2712] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2713 : rows2713 = (r041728.drop 94).take 14 := by decide +kernel
theorem actual2713 (r : LabelGraph.Row) (hr : r ∈ rows2713) : r ∈ blockRows := by
  rw [src2713] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2714 : rows2714 = (r041728.drop 108).take 14 := by decide +kernel
theorem actual2714 (r : LabelGraph.Row) (hr : r ∈ rows2714) : r ∈ blockRows := by
  rw [src2714] at hr
  exact chunk41728 (mem_slice rfl hr)

private theorem src2715 : rows2715 = (r041728.drop 122).take 6 ++ (r041856.drop 0).take 8 := by decide +kernel
theorem actual2715 (r : LabelGraph.Row) (hr : r ∈ rows2715) : r ∈ blockRows := by
  rw [src2715] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk41728 (mem_slice rfl h)) (fun h => chunk41856 (mem_slice rfl h))

private theorem src2716 : rows2716 = (r041856.drop 8).take 14 := by decide +kernel
theorem actual2716 (r : LabelGraph.Row) (hr : r ∈ rows2716) : r ∈ blockRows := by
  rw [src2716] at hr
  exact chunk41856 (mem_slice rfl hr)

private theorem src2717 : rows2717 = (r041856.drop 22).take 14 := by decide +kernel
theorem actual2717 (r : LabelGraph.Row) (hr : r ∈ rows2717) : r ∈ blockRows := by
  rw [src2717] at hr
  exact chunk41856 (mem_slice rfl hr)

private theorem src2718 : rows2718 = (r041856.drop 36).take 14 := by decide +kernel
theorem actual2718 (r : LabelGraph.Row) (hr : r ∈ rows2718) : r ∈ blockRows := by
  rw [src2718] at hr
  exact chunk41856 (mem_slice rfl hr)

private theorem src2719 : rows2719 = (r041856.drop 50).take 14 := by decide +kernel
theorem actual2719 (r : LabelGraph.Row) (hr : r ∈ rows2719) : r ∈ blockRows := by
  rw [src2719] at hr
  exact chunk41856 (mem_slice rfl hr)

private theorem src2720 : rows2720 = (r041856.drop 64).take 14 := by decide +kernel
theorem actual2720 (r : LabelGraph.Row) (hr : r ∈ rows2720) : r ∈ blockRows := by
  rw [src2720] at hr
  exact chunk41856 (mem_slice rfl hr)

private theorem src2721 : rows2721 = (r041856.drop 78).take 14 := by decide +kernel
theorem actual2721 (r : LabelGraph.Row) (hr : r ∈ rows2721) : r ∈ blockRows := by
  rw [src2721] at hr
  exact chunk41856 (mem_slice rfl hr)

theorem refl780 : ∀ r ∈ rows780, ∃ q ∈ rows2721, MirrorRow r q :=
  reflectRow_reached rows780 rows2721 (by decide +kernel)

theorem refl781 : ∀ r ∈ rows781, ∃ q ∈ rows2720, MirrorRow r q :=
  reflectRow_reached rows781 rows2720 (by decide +kernel)

theorem refl782 : ∀ r ∈ rows782, ∃ q ∈ rows2719, MirrorRow r q :=
  reflectRow_reached rows782 rows2719 (by decide +kernel)

theorem refl783 : ∀ r ∈ rows783, ∃ q ∈ rows2718, MirrorRow r q :=
  reflectRow_reached rows783 rows2718 (by decide +kernel)

theorem refl784 : ∀ r ∈ rows784, ∃ q ∈ rows2717, MirrorRow r q :=
  reflectRow_reached rows784 rows2717 (by decide +kernel)

theorem refl785 : ∀ r ∈ rows785, ∃ q ∈ rows2716, MirrorRow r q :=
  reflectRow_reached rows785 rows2716 (by decide +kernel)

theorem refl786 : ∀ r ∈ rows786, ∃ q ∈ rows2715, MirrorRow r q :=
  reflectRow_reached rows786 rows2715 (by decide +kernel)

theorem refl787 : ∀ r ∈ rows787, ∃ q ∈ rows2714, MirrorRow r q :=
  reflectRow_reached rows787 rows2714 (by decide +kernel)

theorem refl788 : ∀ r ∈ rows788, ∃ q ∈ rows2713, MirrorRow r q :=
  reflectRow_reached rows788 rows2713 (by decide +kernel)

theorem refl789 : ∀ r ∈ rows789, ∃ q ∈ rows2712, MirrorRow r q :=
  reflectRow_reached rows789 rows2712 (by decide +kernel)

theorem refl790 : ∀ r ∈ rows790, ∃ q ∈ rows2711, MirrorRow r q :=
  reflectRow_reached rows790 rows2711 (by decide +kernel)

theorem refl791 : ∀ r ∈ rows791, ∃ q ∈ rows2710, MirrorRow r q :=
  reflectRow_reached rows791 rows2710 (by decide +kernel)

theorem refl792 : ∀ r ∈ rows792, ∃ q ∈ rows2709, MirrorRow r q :=
  reflectRow_reached rows792 rows2709 (by decide +kernel)

theorem refl793 : ∀ r ∈ rows793, ∃ q ∈ rows2708, MirrorRow r q :=
  reflectRow_reached rows793 rows2708 (by decide +kernel)

theorem refl794 : ∀ r ∈ rows794, ∃ q ∈ rows2707, MirrorRow r q :=
  reflectRow_reached rows794 rows2707 (by decide +kernel)

theorem refl795 : ∀ r ∈ rows795, ∃ q ∈ rows2706, MirrorRow r q :=
  reflectRow_reached rows795 rows2706 (by decide +kernel)

theorem refl796 : ∀ r ∈ rows796, ∃ q ∈ rows2705, MirrorRow r q :=
  reflectRow_reached rows796 rows2705 (by decide +kernel)

theorem refl797 : ∀ r ∈ rows797, ∃ q ∈ rows2704, MirrorRow r q :=
  reflectRow_reached rows797 rows2704 (by decide +kernel)

theorem refl798 : ∀ r ∈ rows798, ∃ q ∈ rows2703, MirrorRow r q :=
  reflectRow_reached rows798 rows2703 (by decide +kernel)

theorem refl799 : ∀ r ∈ rows799, ∃ q ∈ rows2702, MirrorRow r q :=
  reflectRow_reached rows799 rows2702 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair780 : RangePair 780 781 :=
  onePair 780 (pair_covered ret_all_complete scope ranks780 linked (by decide +kernel) 780 22 (by decide)
    rows780 rows2721 actual780 actual2721 refl780 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check780))

private theorem pair781 : RangePair 781 782 :=
  onePair 781 (pair_covered ret_all_complete scope ranks781 linked (by decide +kernel) 781 22 (by decide)
    rows781 rows2720 actual781 actual2720 refl781 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check781))

private theorem pair782 : RangePair 782 783 :=
  onePair 782 (pair_covered ret_all_complete scope ranks782 linked (by decide +kernel) 782 22 (by decide)
    rows782 rows2719 actual782 actual2719 refl782 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check782))

private theorem pair783 : RangePair 783 784 :=
  onePair 783 (pair_covered ret_all_complete scope ranks783 linked (by decide +kernel) 783 22 (by decide)
    rows783 rows2718 actual783 actual2718 refl783 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check783))

private theorem pair784 : RangePair 784 785 :=
  onePair 784 (pair_covered ret_all_complete scope ranks784 linked (by decide +kernel) 784 22 (by decide)
    rows784 rows2717 actual784 actual2717 refl784 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check784))

private theorem pair785 : RangePair 785 786 :=
  onePair 785 (pair_covered ret_all_complete scope ranks785 linked (by decide +kernel) 785 22 (by decide)
    rows785 rows2716 actual785 actual2716 refl785 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check785))

private theorem pair786 : RangePair 786 787 :=
  onePair 786 (pair_covered ret_all_complete scope ranks786 linked (by decide +kernel) 786 22 (by decide)
    rows786 rows2715 actual786 actual2715 refl786 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check786))

private theorem pair787 : RangePair 787 788 :=
  onePair 787 (pair_covered ret_all_complete scope ranks787 linked (by decide +kernel) 787 22 (by decide)
    rows787 rows2714 actual787 actual2714 refl787 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check787))

private theorem pair788 : RangePair 788 789 :=
  onePair 788 (pair_covered ret_all_complete scope ranks788 linked (by decide +kernel) 788 22 (by decide)
    rows788 rows2713 actual788 actual2713 refl788 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check788))

private theorem pair789 : RangePair 789 790 :=
  onePair 789 (pair_covered ret_all_complete scope ranks789 linked (by decide +kernel) 789 22 (by decide)
    rows789 rows2712 actual789 actual2712 refl789 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check789))

private theorem pair790 : RangePair 790 791 :=
  onePair 790 (pair_covered ret_all_complete scope ranks790 linked (by decide +kernel) 790 22 (by decide)
    rows790 rows2711 actual790 actual2711 refl790 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check790))

private theorem pair791 : RangePair 791 792 :=
  onePair 791 (pair_covered ret_all_complete scope ranks791 linked (by decide +kernel) 791 22 (by decide)
    rows791 rows2710 actual791 actual2710 refl791 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check791))

private theorem pair792 : RangePair 792 793 :=
  onePair 792 (pair_covered ret_all_complete scope ranks792 linked (by decide +kernel) 792 22 (by decide)
    rows792 rows2709 actual792 actual2709 refl792 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check792))

private theorem pair793 : RangePair 793 794 :=
  onePair 793 (pair_covered ret_all_complete scope ranks793 linked (by decide +kernel) 793 22 (by decide)
    rows793 rows2708 actual793 actual2708 refl793 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check793))

private theorem pair794 : RangePair 794 795 :=
  onePair 794 (pair_covered ret_all_complete scope ranks794 linked (by decide +kernel) 794 22 (by decide)
    rows794 rows2707 actual794 actual2707 refl794 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check794))

private theorem pair795 : RangePair 795 796 :=
  onePair 795 (pair_covered ret_all_complete scope ranks795 linked (by decide +kernel) 795 22 (by decide)
    rows795 rows2706 actual795 actual2706 refl795 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check795))

private theorem pair796 : RangePair 796 797 :=
  onePair 796 (pair_covered ret_all_complete scope ranks796 linked (by decide +kernel) 796 22 (by decide)
    rows796 rows2705 actual796 actual2705 refl796 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check796))

private theorem pair797 : RangePair 797 798 :=
  onePair 797 (pair_covered ret_all_complete scope ranks797 linked (by decide +kernel) 797 22 (by decide)
    rows797 rows2704 actual797 actual2704 refl797 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check797))

private theorem pair798 : RangePair 798 799 :=
  onePair 798 (pair_covered ret_all_complete scope ranks798 linked (by decide +kernel) 798 22 (by decide)
    rows798 rows2703 actual798 actual2703 refl798 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check798))

private theorem pair799 : RangePair 799 800 :=
  onePair 799 (pair_covered ret_all_complete scope ranks799 linked (by decide +kernel) 799 22 (by decide)
    rows799 rows2702 actual799 actual2702 refl799 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check799))

theorem complete : RangePair 780 800 := 
  (joinPair (joinPair (joinPair (joinPair pair780 pair781) (joinPair pair782 (joinPair pair783 pair784))) (joinPair (joinPair pair785 pair786) (joinPair pair787 (joinPair pair788 pair789)))) (joinPair (joinPair (joinPair pair790 pair791) (joinPair pair792 (joinPair pair793 pair794))) (joinPair (joinPair pair795 pair796) (joinPair pair797 (joinPair pair798 pair799)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0780_0800
