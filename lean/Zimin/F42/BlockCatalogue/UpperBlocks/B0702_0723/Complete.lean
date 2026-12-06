import Zimin.F42.BlockCatalogue.UpperBlocks.B0702_0723.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0702_0723
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk12928 {r : LabelGraph.Row} (h : r ∈ r012928) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk13056 {r : LabelGraph.Row} (h : r ∈ r013056) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk13184 {r : LabelGraph.Row} (h : r ∈ r013184) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk42496 {r : LabelGraph.Row} (h : r ∈ r042496) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk42624 {r : LabelGraph.Row} (h : r ∈ r042624) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk42752 {r : LabelGraph.Row} (h : r ∈ r042752) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src702 : rows702 = (r012928.drop 16).take 15 := by decide +kernel
theorem actual702 (r : LabelGraph.Row) (hr : r ∈ rows702) : r ∈ blockRows := by
  rw [src702] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src703 : rows703 = (r012928.drop 31).take 10 := by decide +kernel
theorem actual703 (r : LabelGraph.Row) (hr : r ∈ rows703) : r ∈ blockRows := by
  rw [src703] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src704 : rows704 = (r012928.drop 41).take 15 := by decide +kernel
theorem actual704 (r : LabelGraph.Row) (hr : r ∈ rows704) : r ∈ blockRows := by
  rw [src704] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src705 : rows705 = (r012928.drop 56).take 15 := by decide +kernel
theorem actual705 (r : LabelGraph.Row) (hr : r ∈ rows705) : r ∈ blockRows := by
  rw [src705] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src706 : rows706 = (r012928.drop 71).take 15 := by decide +kernel
theorem actual706 (r : LabelGraph.Row) (hr : r ∈ rows706) : r ∈ blockRows := by
  rw [src706] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src707 : rows707 = (r012928.drop 86).take 15 := by decide +kernel
theorem actual707 (r : LabelGraph.Row) (hr : r ∈ rows707) : r ∈ blockRows := by
  rw [src707] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src708 : rows708 = (r012928.drop 101).take 10 := by decide +kernel
theorem actual708 (r : LabelGraph.Row) (hr : r ∈ rows708) : r ∈ blockRows := by
  rw [src708] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src709 : rows709 = (r012928.drop 111).take 15 := by decide +kernel
theorem actual709 (r : LabelGraph.Row) (hr : r ∈ rows709) : r ∈ blockRows := by
  rw [src709] at hr
  exact chunk12928 (mem_slice rfl hr)

private theorem src710 : rows710 = (r012928.drop 126).take 2 ++ (r013056.drop 0).take 13 := by decide +kernel
theorem actual710 (r : LabelGraph.Row) (hr : r ∈ rows710) : r ∈ blockRows := by
  rw [src710] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk12928 (mem_slice rfl h)) (fun h => chunk13056 (mem_slice rfl h))

private theorem src711 : rows711 = (r013056.drop 13).take 15 := by decide +kernel
theorem actual711 (r : LabelGraph.Row) (hr : r ∈ rows711) : r ∈ blockRows := by
  rw [src711] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src712 : rows712 = (r013056.drop 28).take 15 := by decide +kernel
theorem actual712 (r : LabelGraph.Row) (hr : r ∈ rows712) : r ∈ blockRows := by
  rw [src712] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src713 : rows713 = (r013056.drop 43).take 10 := by decide +kernel
theorem actual713 (r : LabelGraph.Row) (hr : r ∈ rows713) : r ∈ blockRows := by
  rw [src713] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src714 : rows714 = (r013056.drop 53).take 15 := by decide +kernel
theorem actual714 (r : LabelGraph.Row) (hr : r ∈ rows714) : r ∈ blockRows := by
  rw [src714] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src715 : rows715 = (r013056.drop 68).take 15 := by decide +kernel
theorem actual715 (r : LabelGraph.Row) (hr : r ∈ rows715) : r ∈ blockRows := by
  rw [src715] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src716 : rows716 = (r013056.drop 83).take 15 := by decide +kernel
theorem actual716 (r : LabelGraph.Row) (hr : r ∈ rows716) : r ∈ blockRows := by
  rw [src716] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src717 : rows717 = (r013056.drop 98).take 15 := by decide +kernel
theorem actual717 (r : LabelGraph.Row) (hr : r ∈ rows717) : r ∈ blockRows := by
  rw [src717] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src718 : rows718 = (r013056.drop 113).take 11 := by decide +kernel
theorem actual718 (r : LabelGraph.Row) (hr : r ∈ rows718) : r ∈ blockRows := by
  rw [src718] at hr
  exact chunk13056 (mem_slice rfl hr)

private theorem src719 : rows719 = (r013056.drop 124).take 4 ++ (r013184.drop 0).take 5 := by decide +kernel
theorem actual719 (r : LabelGraph.Row) (hr : r ∈ rows719) : r ∈ blockRows := by
  rw [src719] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk13056 (mem_slice rfl h)) (fun h => chunk13184 (mem_slice rfl h))

private theorem src720 : rows720 = (r013184.drop 5).take 9 := by decide +kernel
theorem actual720 (r : LabelGraph.Row) (hr : r ∈ rows720) : r ∈ blockRows := by
  rw [src720] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src721 : rows721 = (r013184.drop 14).take 9 := by decide +kernel
theorem actual721 (r : LabelGraph.Row) (hr : r ∈ rows721) : r ∈ blockRows := by
  rw [src721] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src722 : rows722 = (r013184.drop 23).take 9 := by decide +kernel
theorem actual722 (r : LabelGraph.Row) (hr : r ∈ rows722) : r ∈ blockRows := by
  rw [src722] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src2779 : rows2779 = (r042496.drop 102).take 9 := by decide +kernel
theorem actual2779 (r : LabelGraph.Row) (hr : r ∈ rows2779) : r ∈ blockRows := by
  rw [src2779] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2780 : rows2780 = (r042496.drop 111).take 9 := by decide +kernel
theorem actual2780 (r : LabelGraph.Row) (hr : r ∈ rows2780) : r ∈ blockRows := by
  rw [src2780] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2781 : rows2781 = (r042496.drop 120).take 8 ++ (r042624.drop 0).take 1 := by decide +kernel
theorem actual2781 (r : LabelGraph.Row) (hr : r ∈ rows2781) : r ∈ blockRows := by
  rw [src2781] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk42496 (mem_slice rfl h)) (fun h => chunk42624 (mem_slice rfl h))

private theorem src2782 : rows2782 = (r042624.drop 1).take 9 := by decide +kernel
theorem actual2782 (r : LabelGraph.Row) (hr : r ∈ rows2782) : r ∈ blockRows := by
  rw [src2782] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2783 : rows2783 = (r042624.drop 10).take 11 := by decide +kernel
theorem actual2783 (r : LabelGraph.Row) (hr : r ∈ rows2783) : r ∈ blockRows := by
  rw [src2783] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2784 : rows2784 = (r042624.drop 21).take 15 := by decide +kernel
theorem actual2784 (r : LabelGraph.Row) (hr : r ∈ rows2784) : r ∈ blockRows := by
  rw [src2784] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2785 : rows2785 = (r042624.drop 36).take 15 := by decide +kernel
theorem actual2785 (r : LabelGraph.Row) (hr : r ∈ rows2785) : r ∈ blockRows := by
  rw [src2785] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2786 : rows2786 = (r042624.drop 51).take 15 := by decide +kernel
theorem actual2786 (r : LabelGraph.Row) (hr : r ∈ rows2786) : r ∈ blockRows := by
  rw [src2786] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2787 : rows2787 = (r042624.drop 66).take 15 := by decide +kernel
theorem actual2787 (r : LabelGraph.Row) (hr : r ∈ rows2787) : r ∈ blockRows := by
  rw [src2787] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2788 : rows2788 = (r042624.drop 81).take 10 := by decide +kernel
theorem actual2788 (r : LabelGraph.Row) (hr : r ∈ rows2788) : r ∈ blockRows := by
  rw [src2788] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2789 : rows2789 = (r042624.drop 91).take 15 := by decide +kernel
theorem actual2789 (r : LabelGraph.Row) (hr : r ∈ rows2789) : r ∈ blockRows := by
  rw [src2789] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2790 : rows2790 = (r042624.drop 106).take 15 := by decide +kernel
theorem actual2790 (r : LabelGraph.Row) (hr : r ∈ rows2790) : r ∈ blockRows := by
  rw [src2790] at hr
  exact chunk42624 (mem_slice rfl hr)

private theorem src2791 : rows2791 = (r042624.drop 121).take 7 ++ (r042752.drop 0).take 8 := by decide +kernel
theorem actual2791 (r : LabelGraph.Row) (hr : r ∈ rows2791) : r ∈ blockRows := by
  rw [src2791] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk42624 (mem_slice rfl h)) (fun h => chunk42752 (mem_slice rfl h))

private theorem src2792 : rows2792 = (r042752.drop 8).take 15 := by decide +kernel
theorem actual2792 (r : LabelGraph.Row) (hr : r ∈ rows2792) : r ∈ blockRows := by
  rw [src2792] at hr
  exact chunk42752 (mem_slice rfl hr)

private theorem src2793 : rows2793 = (r042752.drop 23).take 10 := by decide +kernel
theorem actual2793 (r : LabelGraph.Row) (hr : r ∈ rows2793) : r ∈ blockRows := by
  rw [src2793] at hr
  exact chunk42752 (mem_slice rfl hr)

private theorem src2794 : rows2794 = (r042752.drop 33).take 15 := by decide +kernel
theorem actual2794 (r : LabelGraph.Row) (hr : r ∈ rows2794) : r ∈ blockRows := by
  rw [src2794] at hr
  exact chunk42752 (mem_slice rfl hr)

private theorem src2795 : rows2795 = (r042752.drop 48).take 15 := by decide +kernel
theorem actual2795 (r : LabelGraph.Row) (hr : r ∈ rows2795) : r ∈ blockRows := by
  rw [src2795] at hr
  exact chunk42752 (mem_slice rfl hr)

private theorem src2796 : rows2796 = (r042752.drop 63).take 15 := by decide +kernel
theorem actual2796 (r : LabelGraph.Row) (hr : r ∈ rows2796) : r ∈ blockRows := by
  rw [src2796] at hr
  exact chunk42752 (mem_slice rfl hr)

private theorem src2797 : rows2797 = (r042752.drop 78).take 15 := by decide +kernel
theorem actual2797 (r : LabelGraph.Row) (hr : r ∈ rows2797) : r ∈ blockRows := by
  rw [src2797] at hr
  exact chunk42752 (mem_slice rfl hr)

private theorem src2798 : rows2798 = (r042752.drop 93).take 10 := by decide +kernel
theorem actual2798 (r : LabelGraph.Row) (hr : r ∈ rows2798) : r ∈ blockRows := by
  rw [src2798] at hr
  exact chunk42752 (mem_slice rfl hr)

private theorem src2799 : rows2799 = (r042752.drop 103).take 15 := by decide +kernel
theorem actual2799 (r : LabelGraph.Row) (hr : r ∈ rows2799) : r ∈ blockRows := by
  rw [src2799] at hr
  exact chunk42752 (mem_slice rfl hr)

theorem refl702 : ∀ r ∈ rows702, ∃ q ∈ rows2799, MirrorRow r q :=
  reflectRow_reached rows702 rows2799 (by decide +kernel)

theorem refl703 : ∀ r ∈ rows703, ∃ q ∈ rows2798, MirrorRow r q :=
  reflectRow_reached rows703 rows2798 (by decide +kernel)

theorem refl704 : ∀ r ∈ rows704, ∃ q ∈ rows2797, MirrorRow r q :=
  reflectRow_reached rows704 rows2797 (by decide +kernel)

theorem refl705 : ∀ r ∈ rows705, ∃ q ∈ rows2796, MirrorRow r q :=
  reflectRow_reached rows705 rows2796 (by decide +kernel)

theorem refl706 : ∀ r ∈ rows706, ∃ q ∈ rows2795, MirrorRow r q :=
  reflectRow_reached rows706 rows2795 (by decide +kernel)

theorem refl707 : ∀ r ∈ rows707, ∃ q ∈ rows2794, MirrorRow r q :=
  reflectRow_reached rows707 rows2794 (by decide +kernel)

theorem refl708 : ∀ r ∈ rows708, ∃ q ∈ rows2793, MirrorRow r q :=
  reflectRow_reached rows708 rows2793 (by decide +kernel)

theorem refl709 : ∀ r ∈ rows709, ∃ q ∈ rows2792, MirrorRow r q :=
  reflectRow_reached rows709 rows2792 (by decide +kernel)

theorem refl710 : ∀ r ∈ rows710, ∃ q ∈ rows2791, MirrorRow r q :=
  reflectRow_reached rows710 rows2791 (by decide +kernel)

theorem refl711 : ∀ r ∈ rows711, ∃ q ∈ rows2790, MirrorRow r q :=
  reflectRow_reached rows711 rows2790 (by decide +kernel)

theorem refl712 : ∀ r ∈ rows712, ∃ q ∈ rows2789, MirrorRow r q :=
  reflectRow_reached rows712 rows2789 (by decide +kernel)

theorem refl713 : ∀ r ∈ rows713, ∃ q ∈ rows2788, MirrorRow r q :=
  reflectRow_reached rows713 rows2788 (by decide +kernel)

theorem refl714 : ∀ r ∈ rows714, ∃ q ∈ rows2787, MirrorRow r q :=
  reflectRow_reached rows714 rows2787 (by decide +kernel)

theorem refl715 : ∀ r ∈ rows715, ∃ q ∈ rows2786, MirrorRow r q :=
  reflectRow_reached rows715 rows2786 (by decide +kernel)

theorem refl716 : ∀ r ∈ rows716, ∃ q ∈ rows2785, MirrorRow r q :=
  reflectRow_reached rows716 rows2785 (by decide +kernel)

theorem refl717 : ∀ r ∈ rows717, ∃ q ∈ rows2784, MirrorRow r q :=
  reflectRow_reached rows717 rows2784 (by decide +kernel)

theorem refl718 : ∀ r ∈ rows718, ∃ q ∈ rows2783, MirrorRow r q :=
  reflectRow_reached rows718 rows2783 (by decide +kernel)

theorem refl719 : ∀ r ∈ rows719, ∃ q ∈ rows2782, MirrorRow r q :=
  reflectRow_reached rows719 rows2782 (by decide +kernel)

theorem refl720 : ∀ r ∈ rows720, ∃ q ∈ rows2781, MirrorRow r q :=
  reflectRow_reached rows720 rows2781 (by decide +kernel)

theorem refl721 : ∀ r ∈ rows721, ∃ q ∈ rows2780, MirrorRow r q :=
  reflectRow_reached rows721 rows2780 (by decide +kernel)

theorem refl722 : ∀ r ∈ rows722, ∃ q ∈ rows2779, MirrorRow r q :=
  reflectRow_reached rows722 rows2779 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair702 : RangePair 702 703 :=
  onePair 702 (pair_covered ret_all_complete scope ranks702 linked (by decide +kernel) 702 22 (by decide)
    rows702 rows2799 actual702 actual2799 refl702 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check702))

private theorem pair703 : RangePair 703 704 :=
  onePair 703 (pair_covered ret_all_complete scope ranks703 linked (by decide +kernel) 703 22 (by decide)
    rows703 rows2798 actual703 actual2798 refl703 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check703))

private theorem pair704 : RangePair 704 705 :=
  onePair 704 (pair_covered ret_all_complete scope ranks704 linked (by decide +kernel) 704 22 (by decide)
    rows704 rows2797 actual704 actual2797 refl704 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check704))

private theorem pair705 : RangePair 705 706 :=
  onePair 705 (pair_covered ret_all_complete scope ranks705 linked (by decide +kernel) 705 22 (by decide)
    rows705 rows2796 actual705 actual2796 refl705 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check705))

private theorem pair706 : RangePair 706 707 :=
  onePair 706 (pair_covered ret_all_complete scope ranks706 linked (by decide +kernel) 706 22 (by decide)
    rows706 rows2795 actual706 actual2795 refl706 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check706))

private theorem pair707 : RangePair 707 708 :=
  onePair 707 (pair_covered ret_all_complete scope ranks707 linked (by decide +kernel) 707 22 (by decide)
    rows707 rows2794 actual707 actual2794 refl707 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check707))

private theorem pair708 : RangePair 708 709 :=
  onePair 708 (pair_covered ret_all_complete scope ranks708 linked (by decide +kernel) 708 22 (by decide)
    rows708 rows2793 actual708 actual2793 refl708 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check708))

private theorem pair709 : RangePair 709 710 :=
  onePair 709 (pair_covered ret_all_complete scope ranks709 linked (by decide +kernel) 709 22 (by decide)
    rows709 rows2792 actual709 actual2792 refl709 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check709))

private theorem pair710 : RangePair 710 711 :=
  onePair 710 (pair_covered ret_all_complete scope ranks710 linked (by decide +kernel) 710 22 (by decide)
    rows710 rows2791 actual710 actual2791 refl710 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check710))

private theorem pair711 : RangePair 711 712 :=
  onePair 711 (pair_covered ret_all_complete scope ranks711 linked (by decide +kernel) 711 22 (by decide)
    rows711 rows2790 actual711 actual2790 refl711 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check711))

private theorem pair712 : RangePair 712 713 :=
  onePair 712 (pair_covered ret_all_complete scope ranks712 linked (by decide +kernel) 712 22 (by decide)
    rows712 rows2789 actual712 actual2789 refl712 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check712))

private theorem pair713 : RangePair 713 714 :=
  onePair 713 (pair_covered ret_all_complete scope ranks713 linked (by decide +kernel) 713 22 (by decide)
    rows713 rows2788 actual713 actual2788 refl713 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check713))

private theorem pair714 : RangePair 714 715 :=
  onePair 714 (pair_covered ret_all_complete scope ranks714 linked (by decide +kernel) 714 22 (by decide)
    rows714 rows2787 actual714 actual2787 refl714 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check714))

private theorem pair715 : RangePair 715 716 :=
  onePair 715 (pair_covered ret_all_complete scope ranks715 linked (by decide +kernel) 715 22 (by decide)
    rows715 rows2786 actual715 actual2786 refl715 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check715))

private theorem pair716 : RangePair 716 717 :=
  onePair 716 (pair_covered ret_all_complete scope ranks716 linked (by decide +kernel) 716 22 (by decide)
    rows716 rows2785 actual716 actual2785 refl716 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check716))

private theorem pair717 : RangePair 717 718 :=
  onePair 717 (pair_covered ret_all_complete scope ranks717 linked (by decide +kernel) 717 22 (by decide)
    rows717 rows2784 actual717 actual2784 refl717 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check717))

private theorem pair718 : RangePair 718 719 :=
  onePair 718 (pair_covered ret_all_complete scope ranks718 linked (by decide +kernel) 718 22 (by decide)
    rows718 rows2783 actual718 actual2783 refl718 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check718))

private theorem pair719 : RangePair 719 720 :=
  onePair 719 (pair_covered ret_all_complete scope ranks719 linked (by decide +kernel) 719 22 (by decide)
    rows719 rows2782 actual719 actual2782 refl719 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check719))

private theorem pair720 : RangePair 720 721 :=
  onePair 720 (pair_covered ret_all_complete scope ranks720 linked (by decide +kernel) 720 22 (by decide)
    rows720 rows2781 actual720 actual2781 refl720 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check720))

private theorem pair721 : RangePair 721 722 :=
  onePair 721 (pair_covered ret_all_complete scope ranks721 linked (by decide +kernel) 721 22 (by decide)
    rows721 rows2780 actual721 actual2780 refl721 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check721))

private theorem pair722 : RangePair 722 723 :=
  onePair 722 (pair_covered ret_all_complete scope ranks722 linked (by decide +kernel) 722 22 (by decide)
    rows722 rows2779 actual722 actual2779 refl722 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check722))

theorem complete : RangePair 702 723 := 
  (joinPair (joinPair (joinPair (joinPair pair702 pair703) (joinPair pair704 (joinPair pair705 pair706))) (joinPair (joinPair pair707 pair708) (joinPair pair709 (joinPair pair710 pair711)))) (joinPair (joinPair (joinPair pair712 pair713) (joinPair pair714 (joinPair pair715 pair716))) (joinPair (joinPair pair717 (joinPair pair718 pair719)) (joinPair pair720 (joinPair pair721 pair722)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0702_0723
