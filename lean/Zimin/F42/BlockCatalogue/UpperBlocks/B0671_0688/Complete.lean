import Zimin.F42.BlockCatalogue.UpperBlocks.B0671_0688.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0671_0688
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk12288 {r : LabelGraph.Row} (h : r ∈ r012288) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk12416 {r : LabelGraph.Row} (h : r ∈ r012416) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk12544 {r : LabelGraph.Row} (h : r ∈ r012544) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk12672 {r : LabelGraph.Row} (h : r ∈ r012672) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk43008 {r : LabelGraph.Row} (h : r ∈ r043008) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43136 {r : LabelGraph.Row} (h : r ∈ r043136) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43264 {r : LabelGraph.Row} (h : r ∈ r043264) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43392 {r : LabelGraph.Row} (h : r ∈ r043392) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src671 : rows671 = (r012288.drop 123).take 5 ++ (r012416.drop 0).take 13 := by decide +kernel
theorem actual671 (r : LabelGraph.Row) (hr : r ∈ rows671) : r ∈ blockRows := by
  rw [src671] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk12288 (mem_slice rfl h)) (fun h => chunk12416 (mem_slice rfl h))

private theorem src672 : rows672 = (r012416.drop 13).take 12 := by decide +kernel
theorem actual672 (r : LabelGraph.Row) (hr : r ∈ rows672) : r ∈ blockRows := by
  rw [src672] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src673 : rows673 = (r012416.drop 25).take 11 := by decide +kernel
theorem actual673 (r : LabelGraph.Row) (hr : r ∈ rows673) : r ∈ blockRows := by
  rw [src673] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src674 : rows674 = (r012416.drop 36).take 15 := by decide +kernel
theorem actual674 (r : LabelGraph.Row) (hr : r ∈ rows674) : r ∈ blockRows := by
  rw [src674] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src675 : rows675 = (r012416.drop 51).take 7 := by decide +kernel
theorem actual675 (r : LabelGraph.Row) (hr : r ∈ rows675) : r ∈ blockRows := by
  rw [src675] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src676 : rows676 = (r012416.drop 58).take 15 := by decide +kernel
theorem actual676 (r : LabelGraph.Row) (hr : r ∈ rows676) : r ∈ blockRows := by
  rw [src676] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src677 : rows677 = (r012416.drop 73).take 13 := by decide +kernel
theorem actual677 (r : LabelGraph.Row) (hr : r ∈ rows677) : r ∈ blockRows := by
  rw [src677] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src678 : rows678 = (r012416.drop 86).take 21 := by decide +kernel
theorem actual678 (r : LabelGraph.Row) (hr : r ∈ rows678) : r ∈ blockRows := by
  rw [src678] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src679 : rows679 = (r012416.drop 107).take 21 := by decide +kernel
theorem actual679 (r : LabelGraph.Row) (hr : r ∈ rows679) : r ∈ blockRows := by
  rw [src679] at hr
  exact chunk12416 (mem_slice rfl hr)

private theorem src680 : rows680 = (r012544.drop 0).take 21 := by decide +kernel
theorem actual680 (r : LabelGraph.Row) (hr : r ∈ rows680) : r ∈ blockRows := by
  rw [src680] at hr
  exact chunk12544 (mem_slice rfl hr)

private theorem src681 : rows681 = (r012544.drop 21).take 21 := by decide +kernel
theorem actual681 (r : LabelGraph.Row) (hr : r ∈ rows681) : r ∈ blockRows := by
  rw [src681] at hr
  exact chunk12544 (mem_slice rfl hr)

private theorem src682 : rows682 = (r012544.drop 42).take 13 := by decide +kernel
theorem actual682 (r : LabelGraph.Row) (hr : r ∈ rows682) : r ∈ blockRows := by
  rw [src682] at hr
  exact chunk12544 (mem_slice rfl hr)

private theorem src683 : rows683 = (r012544.drop 55).take 21 := by decide +kernel
theorem actual683 (r : LabelGraph.Row) (hr : r ∈ rows683) : r ∈ blockRows := by
  rw [src683] at hr
  exact chunk12544 (mem_slice rfl hr)

private theorem src684 : rows684 = (r012544.drop 76).take 21 := by decide +kernel
theorem actual684 (r : LabelGraph.Row) (hr : r ∈ rows684) : r ∈ blockRows := by
  rw [src684] at hr
  exact chunk12544 (mem_slice rfl hr)

private theorem src685 : rows685 = (r012544.drop 97).take 21 := by decide +kernel
theorem actual685 (r : LabelGraph.Row) (hr : r ∈ rows685) : r ∈ blockRows := by
  rw [src685] at hr
  exact chunk12544 (mem_slice rfl hr)

private theorem src686 : rows686 = (r012544.drop 118).take 10 ++ (r012672.drop 0).take 11 := by decide +kernel
theorem actual686 (r : LabelGraph.Row) (hr : r ∈ rows686) : r ∈ blockRows := by
  rw [src686] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk12544 (mem_slice rfl h)) (fun h => chunk12672 (mem_slice rfl h))

private theorem src687 : rows687 = (r012672.drop 11).take 13 := by decide +kernel
theorem actual687 (r : LabelGraph.Row) (hr : r ∈ rows687) : r ∈ blockRows := by
  rw [src687] at hr
  exact chunk12672 (mem_slice rfl hr)

private theorem src2814 : rows2814 = (r043008.drop 110).take 13 := by decide +kernel
theorem actual2814 (r : LabelGraph.Row) (hr : r ∈ rows2814) : r ∈ blockRows := by
  rw [src2814] at hr
  exact chunk43008 (mem_slice rfl hr)

private theorem src2815 : rows2815 = (r043008.drop 123).take 5 ++ (r043136.drop 0).take 16 := by decide +kernel
theorem actual2815 (r : LabelGraph.Row) (hr : r ∈ rows2815) : r ∈ blockRows := by
  rw [src2815] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43008 (mem_slice rfl h)) (fun h => chunk43136 (mem_slice rfl h))

private theorem src2816 : rows2816 = (r043136.drop 16).take 21 := by decide +kernel
theorem actual2816 (r : LabelGraph.Row) (hr : r ∈ rows2816) : r ∈ blockRows := by
  rw [src2816] at hr
  exact chunk43136 (mem_slice rfl hr)

private theorem src2817 : rows2817 = (r043136.drop 37).take 21 := by decide +kernel
theorem actual2817 (r : LabelGraph.Row) (hr : r ∈ rows2817) : r ∈ blockRows := by
  rw [src2817] at hr
  exact chunk43136 (mem_slice rfl hr)

private theorem src2818 : rows2818 = (r043136.drop 58).take 21 := by decide +kernel
theorem actual2818 (r : LabelGraph.Row) (hr : r ∈ rows2818) : r ∈ blockRows := by
  rw [src2818] at hr
  exact chunk43136 (mem_slice rfl hr)

private theorem src2819 : rows2819 = (r043136.drop 79).take 13 := by decide +kernel
theorem actual2819 (r : LabelGraph.Row) (hr : r ∈ rows2819) : r ∈ blockRows := by
  rw [src2819] at hr
  exact chunk43136 (mem_slice rfl hr)

private theorem src2820 : rows2820 = (r043136.drop 92).take 21 := by decide +kernel
theorem actual2820 (r : LabelGraph.Row) (hr : r ∈ rows2820) : r ∈ blockRows := by
  rw [src2820] at hr
  exact chunk43136 (mem_slice rfl hr)

private theorem src2821 : rows2821 = (r043136.drop 113).take 15 ++ (r043264.drop 0).take 6 := by decide +kernel
theorem actual2821 (r : LabelGraph.Row) (hr : r ∈ rows2821) : r ∈ blockRows := by
  rw [src2821] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43136 (mem_slice rfl h)) (fun h => chunk43264 (mem_slice rfl h))

private theorem src2822 : rows2822 = (r043264.drop 6).take 21 := by decide +kernel
theorem actual2822 (r : LabelGraph.Row) (hr : r ∈ rows2822) : r ∈ blockRows := by
  rw [src2822] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2823 : rows2823 = (r043264.drop 27).take 21 := by decide +kernel
theorem actual2823 (r : LabelGraph.Row) (hr : r ∈ rows2823) : r ∈ blockRows := by
  rw [src2823] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2824 : rows2824 = (r043264.drop 48).take 13 := by decide +kernel
theorem actual2824 (r : LabelGraph.Row) (hr : r ∈ rows2824) : r ∈ blockRows := by
  rw [src2824] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2825 : rows2825 = (r043264.drop 61).take 15 := by decide +kernel
theorem actual2825 (r : LabelGraph.Row) (hr : r ∈ rows2825) : r ∈ blockRows := by
  rw [src2825] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2826 : rows2826 = (r043264.drop 76).take 7 := by decide +kernel
theorem actual2826 (r : LabelGraph.Row) (hr : r ∈ rows2826) : r ∈ blockRows := by
  rw [src2826] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2827 : rows2827 = (r043264.drop 83).take 15 := by decide +kernel
theorem actual2827 (r : LabelGraph.Row) (hr : r ∈ rows2827) : r ∈ blockRows := by
  rw [src2827] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2828 : rows2828 = (r043264.drop 98).take 11 := by decide +kernel
theorem actual2828 (r : LabelGraph.Row) (hr : r ∈ rows2828) : r ∈ blockRows := by
  rw [src2828] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2829 : rows2829 = (r043264.drop 109).take 12 := by decide +kernel
theorem actual2829 (r : LabelGraph.Row) (hr : r ∈ rows2829) : r ∈ blockRows := by
  rw [src2829] at hr
  exact chunk43264 (mem_slice rfl hr)

private theorem src2830 : rows2830 = (r043264.drop 121).take 7 ++ (r043392.drop 0).take 11 := by decide +kernel
theorem actual2830 (r : LabelGraph.Row) (hr : r ∈ rows2830) : r ∈ blockRows := by
  rw [src2830] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43264 (mem_slice rfl h)) (fun h => chunk43392 (mem_slice rfl h))

theorem refl671 : ∀ r ∈ rows671, ∃ q ∈ rows2830, MirrorRow r q :=
  reflectRow_reached rows671 rows2830 (by decide +kernel)

theorem refl672 : ∀ r ∈ rows672, ∃ q ∈ rows2829, MirrorRow r q :=
  reflectRow_reached rows672 rows2829 (by decide +kernel)

theorem refl673 : ∀ r ∈ rows673, ∃ q ∈ rows2828, MirrorRow r q :=
  reflectRow_reached rows673 rows2828 (by decide +kernel)

theorem refl674 : ∀ r ∈ rows674, ∃ q ∈ rows2827, MirrorRow r q :=
  reflectRow_reached rows674 rows2827 (by decide +kernel)

theorem refl675 : ∀ r ∈ rows675, ∃ q ∈ rows2826, MirrorRow r q :=
  reflectRow_reached rows675 rows2826 (by decide +kernel)

theorem refl676 : ∀ r ∈ rows676, ∃ q ∈ rows2825, MirrorRow r q :=
  reflectRow_reached rows676 rows2825 (by decide +kernel)

theorem refl677 : ∀ r ∈ rows677, ∃ q ∈ rows2824, MirrorRow r q :=
  reflectRow_reached rows677 rows2824 (by decide +kernel)

theorem refl678 : ∀ r ∈ rows678, ∃ q ∈ rows2823, MirrorRow r q :=
  reflectRow_reached rows678 rows2823 (by decide +kernel)

theorem refl679 : ∀ r ∈ rows679, ∃ q ∈ rows2822, MirrorRow r q :=
  reflectRow_reached rows679 rows2822 (by decide +kernel)

theorem refl680 : ∀ r ∈ rows680, ∃ q ∈ rows2821, MirrorRow r q :=
  reflectRow_reached rows680 rows2821 (by decide +kernel)

theorem refl681 : ∀ r ∈ rows681, ∃ q ∈ rows2820, MirrorRow r q :=
  reflectRow_reached rows681 rows2820 (by decide +kernel)

theorem refl682 : ∀ r ∈ rows682, ∃ q ∈ rows2819, MirrorRow r q :=
  reflectRow_reached rows682 rows2819 (by decide +kernel)

theorem refl683 : ∀ r ∈ rows683, ∃ q ∈ rows2818, MirrorRow r q :=
  reflectRow_reached rows683 rows2818 (by decide +kernel)

theorem refl684 : ∀ r ∈ rows684, ∃ q ∈ rows2817, MirrorRow r q :=
  reflectRow_reached rows684 rows2817 (by decide +kernel)

theorem refl685 : ∀ r ∈ rows685, ∃ q ∈ rows2816, MirrorRow r q :=
  reflectRow_reached rows685 rows2816 (by decide +kernel)

theorem refl686 : ∀ r ∈ rows686, ∃ q ∈ rows2815, MirrorRow r q :=
  reflectRow_reached rows686 rows2815 (by decide +kernel)

theorem refl687 : ∀ r ∈ rows687, ∃ q ∈ rows2814, MirrorRow r q :=
  reflectRow_reached rows687 rows2814 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair671 : RangePair 671 672 :=
  onePair 671 (pair_covered ret_all_complete scope ranks671 linked (by decide +kernel) 671 22 (by decide)
    rows671 rows2830 actual671 actual2830 refl671 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check671))

private theorem pair672 : RangePair 672 673 :=
  onePair 672 (pair_covered ret_all_complete scope ranks672 linked (by decide +kernel) 672 22 (by decide)
    rows672 rows2829 actual672 actual2829 refl672 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check672))

private theorem pair673 : RangePair 673 674 :=
  onePair 673 (pair_covered ret_all_complete scope ranks673 linked (by decide +kernel) 673 22 (by decide)
    rows673 rows2828 actual673 actual2828 refl673 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check673))

private theorem pair674 : RangePair 674 675 :=
  onePair 674 (pair_covered ret_all_complete scope ranks674 linked (by decide +kernel) 674 22 (by decide)
    rows674 rows2827 actual674 actual2827 refl674 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check674))

private theorem pair675 : RangePair 675 676 :=
  onePair 675 (pair_covered ret_all_complete scope ranks675 linked (by decide +kernel) 675 22 (by decide)
    rows675 rows2826 actual675 actual2826 refl675 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check675))

private theorem pair676 : RangePair 676 677 :=
  onePair 676 (pair_covered ret_all_complete scope ranks676 linked (by decide +kernel) 676 22 (by decide)
    rows676 rows2825 actual676 actual2825 refl676 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check676))

private theorem pair677 : RangePair 677 678 :=
  onePair 677 (pair_covered ret_all_complete scope ranks677 linked (by decide +kernel) 677 22 (by decide)
    rows677 rows2824 actual677 actual2824 refl677 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check677))

private theorem pair678 : RangePair 678 679 :=
  onePair 678 (pair_covered ret_all_complete scope ranks678 linked (by decide +kernel) 678 22 (by decide)
    rows678 rows2823 actual678 actual2823 refl678 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check678))

private theorem pair679 : RangePair 679 680 :=
  onePair 679 (pair_covered ret_all_complete scope ranks679 linked (by decide +kernel) 679 22 (by decide)
    rows679 rows2822 actual679 actual2822 refl679 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check679))

private theorem pair680 : RangePair 680 681 :=
  onePair 680 (pair_covered ret_all_complete scope ranks680 linked (by decide +kernel) 680 22 (by decide)
    rows680 rows2821 actual680 actual2821 refl680 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check680))

private theorem pair681 : RangePair 681 682 :=
  onePair 681 (pair_covered ret_all_complete scope ranks681 linked (by decide +kernel) 681 22 (by decide)
    rows681 rows2820 actual681 actual2820 refl681 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check681))

private theorem pair682 : RangePair 682 683 :=
  onePair 682 (pair_covered ret_all_complete scope ranks682 linked (by decide +kernel) 682 22 (by decide)
    rows682 rows2819 actual682 actual2819 refl682 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check682))

private theorem pair683 : RangePair 683 684 :=
  onePair 683 (pair_covered ret_all_complete scope ranks683 linked (by decide +kernel) 683 22 (by decide)
    rows683 rows2818 actual683 actual2818 refl683 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check683))

private theorem pair684 : RangePair 684 685 :=
  onePair 684 (pair_covered ret_all_complete scope ranks684 linked (by decide +kernel) 684 22 (by decide)
    rows684 rows2817 actual684 actual2817 refl684 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check684))

private theorem pair685 : RangePair 685 686 :=
  onePair 685 (pair_covered ret_all_complete scope ranks685 linked (by decide +kernel) 685 22 (by decide)
    rows685 rows2816 actual685 actual2816 refl685 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check685))

private theorem pair686 : RangePair 686 687 :=
  onePair 686 (pair_covered ret_all_complete scope ranks686 linked (by decide +kernel) 686 22 (by decide)
    rows686 rows2815 actual686 actual2815 refl686 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check686))

private theorem pair687 : RangePair 687 688 :=
  onePair 687 (pair_covered ret_all_complete scope ranks687 linked (by decide +kernel) 687 22 (by decide)
    rows687 rows2814 actual687 actual2814 refl687 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check687))

theorem complete : RangePair 671 688 := 
  (joinPair (joinPair (joinPair (joinPair pair671 pair672) (joinPair pair673 pair674)) (joinPair (joinPair pair675 pair676) (joinPair pair677 pair678))) (joinPair (joinPair (joinPair pair679 pair680) (joinPair pair681 pair682)) (joinPair (joinPair pair683 pair684) (joinPair pair685 (joinPair pair686 pair687)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0671_0688
