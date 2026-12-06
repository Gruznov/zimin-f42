import Zimin.F42.BlockCatalogue.UpperBlocks.B0723_0755.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0723_0755
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk13184 {r : LabelGraph.Row} (h : r ∈ r013184) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk13312 {r : LabelGraph.Row} (h : r ∈ r013312) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk13440 {r : LabelGraph.Row} (h : r ∈ r013440) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk42240 {r : LabelGraph.Row} (h : r ∈ r042240) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk42368 {r : LabelGraph.Row} (h : r ∈ r042368) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk42496 {r : LabelGraph.Row} (h : r ∈ r042496) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src723 : rows723 = (r013184.drop 32).take 9 := by decide +kernel
theorem actual723 (r : LabelGraph.Row) (hr : r ∈ rows723) : r ∈ blockRows := by
  rw [src723] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src724 : rows724 = (r013184.drop 41).take 9 := by decide +kernel
theorem actual724 (r : LabelGraph.Row) (hr : r ∈ rows724) : r ∈ blockRows := by
  rw [src724] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src725 : rows725 = (r013184.drop 50).take 9 := by decide +kernel
theorem actual725 (r : LabelGraph.Row) (hr : r ∈ rows725) : r ∈ blockRows := by
  rw [src725] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src726 : rows726 = (r013184.drop 59).take 9 := by decide +kernel
theorem actual726 (r : LabelGraph.Row) (hr : r ∈ rows726) : r ∈ blockRows := by
  rw [src726] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src727 : rows727 = (r013184.drop 68).take 9 := by decide +kernel
theorem actual727 (r : LabelGraph.Row) (hr : r ∈ rows727) : r ∈ blockRows := by
  rw [src727] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src728 : rows728 = (r013184.drop 77).take 9 := by decide +kernel
theorem actual728 (r : LabelGraph.Row) (hr : r ∈ rows728) : r ∈ blockRows := by
  rw [src728] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src729 : rows729 = (r013184.drop 86).take 9 := by decide +kernel
theorem actual729 (r : LabelGraph.Row) (hr : r ∈ rows729) : r ∈ blockRows := by
  rw [src729] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src730 : rows730 = (r013184.drop 95).take 9 := by decide +kernel
theorem actual730 (r : LabelGraph.Row) (hr : r ∈ rows730) : r ∈ blockRows := by
  rw [src730] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src731 : rows731 = (r013184.drop 104).take 9 := by decide +kernel
theorem actual731 (r : LabelGraph.Row) (hr : r ∈ rows731) : r ∈ blockRows := by
  rw [src731] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src732 : rows732 = (r013184.drop 113).take 9 := by decide +kernel
theorem actual732 (r : LabelGraph.Row) (hr : r ∈ rows732) : r ∈ blockRows := by
  rw [src732] at hr
  exact chunk13184 (mem_slice rfl hr)

private theorem src733 : rows733 = (r013184.drop 122).take 6 ++ (r013312.drop 0).take 3 := by decide +kernel
theorem actual733 (r : LabelGraph.Row) (hr : r ∈ rows733) : r ∈ blockRows := by
  rw [src733] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk13184 (mem_slice rfl h)) (fun h => chunk13312 (mem_slice rfl h))

private theorem src734 : rows734 = (r013312.drop 3).take 9 := by decide +kernel
theorem actual734 (r : LabelGraph.Row) (hr : r ∈ rows734) : r ∈ blockRows := by
  rw [src734] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src735 : rows735 = (r013312.drop 12).take 10 := by decide +kernel
theorem actual735 (r : LabelGraph.Row) (hr : r ∈ rows735) : r ∈ blockRows := by
  rw [src735] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src736 : rows736 = (r013312.drop 22).take 10 := by decide +kernel
theorem actual736 (r : LabelGraph.Row) (hr : r ∈ rows736) : r ∈ blockRows := by
  rw [src736] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src737 : rows737 = (r013312.drop 32).take 10 := by decide +kernel
theorem actual737 (r : LabelGraph.Row) (hr : r ∈ rows737) : r ∈ blockRows := by
  rw [src737] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src738 : rows738 = (r013312.drop 42).take 10 := by decide +kernel
theorem actual738 (r : LabelGraph.Row) (hr : r ∈ rows738) : r ∈ blockRows := by
  rw [src738] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src739 : rows739 = (r013312.drop 52).take 11 := by decide +kernel
theorem actual739 (r : LabelGraph.Row) (hr : r ∈ rows739) : r ∈ blockRows := by
  rw [src739] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src740 : rows740 = (r013312.drop 63).take 10 := by decide +kernel
theorem actual740 (r : LabelGraph.Row) (hr : r ∈ rows740) : r ∈ blockRows := by
  rw [src740] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src741 : rows741 = (r013312.drop 73).take 10 := by decide +kernel
theorem actual741 (r : LabelGraph.Row) (hr : r ∈ rows741) : r ∈ blockRows := by
  rw [src741] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src742 : rows742 = (r013312.drop 83).take 10 := by decide +kernel
theorem actual742 (r : LabelGraph.Row) (hr : r ∈ rows742) : r ∈ blockRows := by
  rw [src742] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src743 : rows743 = (r013312.drop 93).take 10 := by decide +kernel
theorem actual743 (r : LabelGraph.Row) (hr : r ∈ rows743) : r ∈ blockRows := by
  rw [src743] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src744 : rows744 = (r013312.drop 103).take 11 := by decide +kernel
theorem actual744 (r : LabelGraph.Row) (hr : r ∈ rows744) : r ∈ blockRows := by
  rw [src744] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src745 : rows745 = (r013312.drop 114).take 10 := by decide +kernel
theorem actual745 (r : LabelGraph.Row) (hr : r ∈ rows745) : r ∈ blockRows := by
  rw [src745] at hr
  exact chunk13312 (mem_slice rfl hr)

private theorem src746 : rows746 = (r013312.drop 124).take 4 ++ (r013440.drop 0).take 6 := by decide +kernel
theorem actual746 (r : LabelGraph.Row) (hr : r ∈ rows746) : r ∈ blockRows := by
  rw [src746] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk13312 (mem_slice rfl h)) (fun h => chunk13440 (mem_slice rfl h))

private theorem src747 : rows747 = (r013440.drop 6).take 10 := by decide +kernel
theorem actual747 (r : LabelGraph.Row) (hr : r ∈ rows747) : r ∈ blockRows := by
  rw [src747] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src748 : rows748 = (r013440.drop 16).take 10 := by decide +kernel
theorem actual748 (r : LabelGraph.Row) (hr : r ∈ rows748) : r ∈ blockRows := by
  rw [src748] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src749 : rows749 = (r013440.drop 26).take 11 := by decide +kernel
theorem actual749 (r : LabelGraph.Row) (hr : r ∈ rows749) : r ∈ blockRows := by
  rw [src749] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src750 : rows750 = (r013440.drop 37).take 10 := by decide +kernel
theorem actual750 (r : LabelGraph.Row) (hr : r ∈ rows750) : r ∈ blockRows := by
  rw [src750] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src751 : rows751 = (r013440.drop 47).take 10 := by decide +kernel
theorem actual751 (r : LabelGraph.Row) (hr : r ∈ rows751) : r ∈ blockRows := by
  rw [src751] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src752 : rows752 = (r013440.drop 57).take 10 := by decide +kernel
theorem actual752 (r : LabelGraph.Row) (hr : r ∈ rows752) : r ∈ blockRows := by
  rw [src752] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src753 : rows753 = (r013440.drop 67).take 10 := by decide +kernel
theorem actual753 (r : LabelGraph.Row) (hr : r ∈ rows753) : r ∈ blockRows := by
  rw [src753] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src754 : rows754 = (r013440.drop 77).take 11 := by decide +kernel
theorem actual754 (r : LabelGraph.Row) (hr : r ∈ rows754) : r ∈ blockRows := by
  rw [src754] at hr
  exact chunk13440 (mem_slice rfl hr)

private theorem src2747 : rows2747 = (r042240.drop 46).take 11 := by decide +kernel
theorem actual2747 (r : LabelGraph.Row) (hr : r ∈ rows2747) : r ∈ blockRows := by
  rw [src2747] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2748 : rows2748 = (r042240.drop 57).take 10 := by decide +kernel
theorem actual2748 (r : LabelGraph.Row) (hr : r ∈ rows2748) : r ∈ blockRows := by
  rw [src2748] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2749 : rows2749 = (r042240.drop 67).take 10 := by decide +kernel
theorem actual2749 (r : LabelGraph.Row) (hr : r ∈ rows2749) : r ∈ blockRows := by
  rw [src2749] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2750 : rows2750 = (r042240.drop 77).take 10 := by decide +kernel
theorem actual2750 (r : LabelGraph.Row) (hr : r ∈ rows2750) : r ∈ blockRows := by
  rw [src2750] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2751 : rows2751 = (r042240.drop 87).take 10 := by decide +kernel
theorem actual2751 (r : LabelGraph.Row) (hr : r ∈ rows2751) : r ∈ blockRows := by
  rw [src2751] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2752 : rows2752 = (r042240.drop 97).take 11 := by decide +kernel
theorem actual2752 (r : LabelGraph.Row) (hr : r ∈ rows2752) : r ∈ blockRows := by
  rw [src2752] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2753 : rows2753 = (r042240.drop 108).take 10 := by decide +kernel
theorem actual2753 (r : LabelGraph.Row) (hr : r ∈ rows2753) : r ∈ blockRows := by
  rw [src2753] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2754 : rows2754 = (r042240.drop 118).take 10 := by decide +kernel
theorem actual2754 (r : LabelGraph.Row) (hr : r ∈ rows2754) : r ∈ blockRows := by
  rw [src2754] at hr
  exact chunk42240 (mem_slice rfl hr)

private theorem src2755 : rows2755 = (r042368.drop 0).take 10 := by decide +kernel
theorem actual2755 (r : LabelGraph.Row) (hr : r ∈ rows2755) : r ∈ blockRows := by
  rw [src2755] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2756 : rows2756 = (r042368.drop 10).take 10 := by decide +kernel
theorem actual2756 (r : LabelGraph.Row) (hr : r ∈ rows2756) : r ∈ blockRows := by
  rw [src2756] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2757 : rows2757 = (r042368.drop 20).take 11 := by decide +kernel
theorem actual2757 (r : LabelGraph.Row) (hr : r ∈ rows2757) : r ∈ blockRows := by
  rw [src2757] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2758 : rows2758 = (r042368.drop 31).take 10 := by decide +kernel
theorem actual2758 (r : LabelGraph.Row) (hr : r ∈ rows2758) : r ∈ blockRows := by
  rw [src2758] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2759 : rows2759 = (r042368.drop 41).take 10 := by decide +kernel
theorem actual2759 (r : LabelGraph.Row) (hr : r ∈ rows2759) : r ∈ blockRows := by
  rw [src2759] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2760 : rows2760 = (r042368.drop 51).take 10 := by decide +kernel
theorem actual2760 (r : LabelGraph.Row) (hr : r ∈ rows2760) : r ∈ blockRows := by
  rw [src2760] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2761 : rows2761 = (r042368.drop 61).take 10 := by decide +kernel
theorem actual2761 (r : LabelGraph.Row) (hr : r ∈ rows2761) : r ∈ blockRows := by
  rw [src2761] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2762 : rows2762 = (r042368.drop 71).take 11 := by decide +kernel
theorem actual2762 (r : LabelGraph.Row) (hr : r ∈ rows2762) : r ∈ blockRows := by
  rw [src2762] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2763 : rows2763 = (r042368.drop 82).take 10 := by decide +kernel
theorem actual2763 (r : LabelGraph.Row) (hr : r ∈ rows2763) : r ∈ blockRows := by
  rw [src2763] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2764 : rows2764 = (r042368.drop 92).take 10 := by decide +kernel
theorem actual2764 (r : LabelGraph.Row) (hr : r ∈ rows2764) : r ∈ blockRows := by
  rw [src2764] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2765 : rows2765 = (r042368.drop 102).take 10 := by decide +kernel
theorem actual2765 (r : LabelGraph.Row) (hr : r ∈ rows2765) : r ∈ blockRows := by
  rw [src2765] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2766 : rows2766 = (r042368.drop 112).take 10 := by decide +kernel
theorem actual2766 (r : LabelGraph.Row) (hr : r ∈ rows2766) : r ∈ blockRows := by
  rw [src2766] at hr
  exact chunk42368 (mem_slice rfl hr)

private theorem src2767 : rows2767 = (r042368.drop 122).take 6 ++ (r042496.drop 0).take 3 := by decide +kernel
theorem actual2767 (r : LabelGraph.Row) (hr : r ∈ rows2767) : r ∈ blockRows := by
  rw [src2767] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk42368 (mem_slice rfl h)) (fun h => chunk42496 (mem_slice rfl h))

private theorem src2768 : rows2768 = (r042496.drop 3).take 9 := by decide +kernel
theorem actual2768 (r : LabelGraph.Row) (hr : r ∈ rows2768) : r ∈ blockRows := by
  rw [src2768] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2769 : rows2769 = (r042496.drop 12).take 9 := by decide +kernel
theorem actual2769 (r : LabelGraph.Row) (hr : r ∈ rows2769) : r ∈ blockRows := by
  rw [src2769] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2770 : rows2770 = (r042496.drop 21).take 9 := by decide +kernel
theorem actual2770 (r : LabelGraph.Row) (hr : r ∈ rows2770) : r ∈ blockRows := by
  rw [src2770] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2771 : rows2771 = (r042496.drop 30).take 9 := by decide +kernel
theorem actual2771 (r : LabelGraph.Row) (hr : r ∈ rows2771) : r ∈ blockRows := by
  rw [src2771] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2772 : rows2772 = (r042496.drop 39).take 9 := by decide +kernel
theorem actual2772 (r : LabelGraph.Row) (hr : r ∈ rows2772) : r ∈ blockRows := by
  rw [src2772] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2773 : rows2773 = (r042496.drop 48).take 9 := by decide +kernel
theorem actual2773 (r : LabelGraph.Row) (hr : r ∈ rows2773) : r ∈ blockRows := by
  rw [src2773] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2774 : rows2774 = (r042496.drop 57).take 9 := by decide +kernel
theorem actual2774 (r : LabelGraph.Row) (hr : r ∈ rows2774) : r ∈ blockRows := by
  rw [src2774] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2775 : rows2775 = (r042496.drop 66).take 9 := by decide +kernel
theorem actual2775 (r : LabelGraph.Row) (hr : r ∈ rows2775) : r ∈ blockRows := by
  rw [src2775] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2776 : rows2776 = (r042496.drop 75).take 9 := by decide +kernel
theorem actual2776 (r : LabelGraph.Row) (hr : r ∈ rows2776) : r ∈ blockRows := by
  rw [src2776] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2777 : rows2777 = (r042496.drop 84).take 9 := by decide +kernel
theorem actual2777 (r : LabelGraph.Row) (hr : r ∈ rows2777) : r ∈ blockRows := by
  rw [src2777] at hr
  exact chunk42496 (mem_slice rfl hr)

private theorem src2778 : rows2778 = (r042496.drop 93).take 9 := by decide +kernel
theorem actual2778 (r : LabelGraph.Row) (hr : r ∈ rows2778) : r ∈ blockRows := by
  rw [src2778] at hr
  exact chunk42496 (mem_slice rfl hr)

theorem refl723 : ∀ r ∈ rows723, ∃ q ∈ rows2778, MirrorRow r q :=
  reflectRow_reached rows723 rows2778 (by decide +kernel)

theorem refl724 : ∀ r ∈ rows724, ∃ q ∈ rows2777, MirrorRow r q :=
  reflectRow_reached rows724 rows2777 (by decide +kernel)

theorem refl725 : ∀ r ∈ rows725, ∃ q ∈ rows2776, MirrorRow r q :=
  reflectRow_reached rows725 rows2776 (by decide +kernel)

theorem refl726 : ∀ r ∈ rows726, ∃ q ∈ rows2775, MirrorRow r q :=
  reflectRow_reached rows726 rows2775 (by decide +kernel)

theorem refl727 : ∀ r ∈ rows727, ∃ q ∈ rows2774, MirrorRow r q :=
  reflectRow_reached rows727 rows2774 (by decide +kernel)

theorem refl728 : ∀ r ∈ rows728, ∃ q ∈ rows2773, MirrorRow r q :=
  reflectRow_reached rows728 rows2773 (by decide +kernel)

theorem refl729 : ∀ r ∈ rows729, ∃ q ∈ rows2772, MirrorRow r q :=
  reflectRow_reached rows729 rows2772 (by decide +kernel)

theorem refl730 : ∀ r ∈ rows730, ∃ q ∈ rows2771, MirrorRow r q :=
  reflectRow_reached rows730 rows2771 (by decide +kernel)

theorem refl731 : ∀ r ∈ rows731, ∃ q ∈ rows2770, MirrorRow r q :=
  reflectRow_reached rows731 rows2770 (by decide +kernel)

theorem refl732 : ∀ r ∈ rows732, ∃ q ∈ rows2769, MirrorRow r q :=
  reflectRow_reached rows732 rows2769 (by decide +kernel)

theorem refl733 : ∀ r ∈ rows733, ∃ q ∈ rows2768, MirrorRow r q :=
  reflectRow_reached rows733 rows2768 (by decide +kernel)

theorem refl734 : ∀ r ∈ rows734, ∃ q ∈ rows2767, MirrorRow r q :=
  reflectRow_reached rows734 rows2767 (by decide +kernel)

theorem refl735 : ∀ r ∈ rows735, ∃ q ∈ rows2766, MirrorRow r q :=
  reflectRow_reached rows735 rows2766 (by decide +kernel)

theorem refl736 : ∀ r ∈ rows736, ∃ q ∈ rows2765, MirrorRow r q :=
  reflectRow_reached rows736 rows2765 (by decide +kernel)

theorem refl737 : ∀ r ∈ rows737, ∃ q ∈ rows2764, MirrorRow r q :=
  reflectRow_reached rows737 rows2764 (by decide +kernel)

theorem refl738 : ∀ r ∈ rows738, ∃ q ∈ rows2763, MirrorRow r q :=
  reflectRow_reached rows738 rows2763 (by decide +kernel)

theorem refl739 : ∀ r ∈ rows739, ∃ q ∈ rows2762, MirrorRow r q :=
  reflectRow_reached rows739 rows2762 (by decide +kernel)

theorem refl740 : ∀ r ∈ rows740, ∃ q ∈ rows2761, MirrorRow r q :=
  reflectRow_reached rows740 rows2761 (by decide +kernel)

theorem refl741 : ∀ r ∈ rows741, ∃ q ∈ rows2760, MirrorRow r q :=
  reflectRow_reached rows741 rows2760 (by decide +kernel)

theorem refl742 : ∀ r ∈ rows742, ∃ q ∈ rows2759, MirrorRow r q :=
  reflectRow_reached rows742 rows2759 (by decide +kernel)

theorem refl743 : ∀ r ∈ rows743, ∃ q ∈ rows2758, MirrorRow r q :=
  reflectRow_reached rows743 rows2758 (by decide +kernel)

theorem refl744 : ∀ r ∈ rows744, ∃ q ∈ rows2757, MirrorRow r q :=
  reflectRow_reached rows744 rows2757 (by decide +kernel)

theorem refl745 : ∀ r ∈ rows745, ∃ q ∈ rows2756, MirrorRow r q :=
  reflectRow_reached rows745 rows2756 (by decide +kernel)

theorem refl746 : ∀ r ∈ rows746, ∃ q ∈ rows2755, MirrorRow r q :=
  reflectRow_reached rows746 rows2755 (by decide +kernel)

theorem refl747 : ∀ r ∈ rows747, ∃ q ∈ rows2754, MirrorRow r q :=
  reflectRow_reached rows747 rows2754 (by decide +kernel)

theorem refl748 : ∀ r ∈ rows748, ∃ q ∈ rows2753, MirrorRow r q :=
  reflectRow_reached rows748 rows2753 (by decide +kernel)

theorem refl749 : ∀ r ∈ rows749, ∃ q ∈ rows2752, MirrorRow r q :=
  reflectRow_reached rows749 rows2752 (by decide +kernel)

theorem refl750 : ∀ r ∈ rows750, ∃ q ∈ rows2751, MirrorRow r q :=
  reflectRow_reached rows750 rows2751 (by decide +kernel)

theorem refl751 : ∀ r ∈ rows751, ∃ q ∈ rows2750, MirrorRow r q :=
  reflectRow_reached rows751 rows2750 (by decide +kernel)

theorem refl752 : ∀ r ∈ rows752, ∃ q ∈ rows2749, MirrorRow r q :=
  reflectRow_reached rows752 rows2749 (by decide +kernel)

theorem refl753 : ∀ r ∈ rows753, ∃ q ∈ rows2748, MirrorRow r q :=
  reflectRow_reached rows753 rows2748 (by decide +kernel)

theorem refl754 : ∀ r ∈ rows754, ∃ q ∈ rows2747, MirrorRow r q :=
  reflectRow_reached rows754 rows2747 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair723 : RangePair 723 724 :=
  onePair 723 (pair_covered ret_all_complete scope ranks723 linked (by decide +kernel) 723 22 (by decide)
    rows723 rows2778 actual723 actual2778 refl723 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check723))

private theorem pair724 : RangePair 724 725 :=
  onePair 724 (pair_covered ret_all_complete scope ranks724 linked (by decide +kernel) 724 22 (by decide)
    rows724 rows2777 actual724 actual2777 refl724 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check724))

private theorem pair725 : RangePair 725 726 :=
  onePair 725 (pair_covered ret_all_complete scope ranks725 linked (by decide +kernel) 725 22 (by decide)
    rows725 rows2776 actual725 actual2776 refl725 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check725))

private theorem pair726 : RangePair 726 727 :=
  onePair 726 (pair_covered ret_all_complete scope ranks726 linked (by decide +kernel) 726 22 (by decide)
    rows726 rows2775 actual726 actual2775 refl726 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check726))

private theorem pair727 : RangePair 727 728 :=
  onePair 727 (pair_covered ret_all_complete scope ranks727 linked (by decide +kernel) 727 22 (by decide)
    rows727 rows2774 actual727 actual2774 refl727 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check727))

private theorem pair728 : RangePair 728 729 :=
  onePair 728 (pair_covered ret_all_complete scope ranks728 linked (by decide +kernel) 728 22 (by decide)
    rows728 rows2773 actual728 actual2773 refl728 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check728))

private theorem pair729 : RangePair 729 730 :=
  onePair 729 (pair_covered ret_all_complete scope ranks729 linked (by decide +kernel) 729 22 (by decide)
    rows729 rows2772 actual729 actual2772 refl729 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check729))

private theorem pair730 : RangePair 730 731 :=
  onePair 730 (pair_covered ret_all_complete scope ranks730 linked (by decide +kernel) 730 22 (by decide)
    rows730 rows2771 actual730 actual2771 refl730 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check730))

private theorem pair731 : RangePair 731 732 :=
  onePair 731 (pair_covered ret_all_complete scope ranks731 linked (by decide +kernel) 731 22 (by decide)
    rows731 rows2770 actual731 actual2770 refl731 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check731))

private theorem pair732 : RangePair 732 733 :=
  onePair 732 (pair_covered ret_all_complete scope ranks732 linked (by decide +kernel) 732 22 (by decide)
    rows732 rows2769 actual732 actual2769 refl732 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check732))

private theorem pair733 : RangePair 733 734 :=
  onePair 733 (pair_covered ret_all_complete scope ranks733 linked (by decide +kernel) 733 22 (by decide)
    rows733 rows2768 actual733 actual2768 refl733 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check733))

private theorem pair734 : RangePair 734 735 :=
  onePair 734 (pair_covered ret_all_complete scope ranks734 linked (by decide +kernel) 734 22 (by decide)
    rows734 rows2767 actual734 actual2767 refl734 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check734))

private theorem pair735 : RangePair 735 736 :=
  onePair 735 (pair_covered ret_all_complete scope ranks735 linked (by decide +kernel) 735 22 (by decide)
    rows735 rows2766 actual735 actual2766 refl735 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check735))

private theorem pair736 : RangePair 736 737 :=
  onePair 736 (pair_covered ret_all_complete scope ranks736 linked (by decide +kernel) 736 22 (by decide)
    rows736 rows2765 actual736 actual2765 refl736 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check736))

private theorem pair737 : RangePair 737 738 :=
  onePair 737 (pair_covered ret_all_complete scope ranks737 linked (by decide +kernel) 737 22 (by decide)
    rows737 rows2764 actual737 actual2764 refl737 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check737))

private theorem pair738 : RangePair 738 739 :=
  onePair 738 (pair_covered ret_all_complete scope ranks738 linked (by decide +kernel) 738 22 (by decide)
    rows738 rows2763 actual738 actual2763 refl738 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check738))

private theorem pair739 : RangePair 739 740 :=
  onePair 739 (pair_covered ret_all_complete scope ranks739 linked (by decide +kernel) 739 22 (by decide)
    rows739 rows2762 actual739 actual2762 refl739 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check739))

private theorem pair740 : RangePair 740 741 :=
  onePair 740 (pair_covered ret_all_complete scope ranks740 linked (by decide +kernel) 740 22 (by decide)
    rows740 rows2761 actual740 actual2761 refl740 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check740))

private theorem pair741 : RangePair 741 742 :=
  onePair 741 (pair_covered ret_all_complete scope ranks741 linked (by decide +kernel) 741 22 (by decide)
    rows741 rows2760 actual741 actual2760 refl741 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check741))

private theorem pair742 : RangePair 742 743 :=
  onePair 742 (pair_covered ret_all_complete scope ranks742 linked (by decide +kernel) 742 22 (by decide)
    rows742 rows2759 actual742 actual2759 refl742 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check742))

private theorem pair743 : RangePair 743 744 :=
  onePair 743 (pair_covered ret_all_complete scope ranks743 linked (by decide +kernel) 743 22 (by decide)
    rows743 rows2758 actual743 actual2758 refl743 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check743))

private theorem pair744 : RangePair 744 745 :=
  onePair 744 (pair_covered ret_all_complete scope ranks744 linked (by decide +kernel) 744 22 (by decide)
    rows744 rows2757 actual744 actual2757 refl744 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check744))

private theorem pair745 : RangePair 745 746 :=
  onePair 745 (pair_covered ret_all_complete scope ranks745 linked (by decide +kernel) 745 22 (by decide)
    rows745 rows2756 actual745 actual2756 refl745 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check745))

private theorem pair746 : RangePair 746 747 :=
  onePair 746 (pair_covered ret_all_complete scope ranks746 linked (by decide +kernel) 746 22 (by decide)
    rows746 rows2755 actual746 actual2755 refl746 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check746))

private theorem pair747 : RangePair 747 748 :=
  onePair 747 (pair_covered ret_all_complete scope ranks747 linked (by decide +kernel) 747 22 (by decide)
    rows747 rows2754 actual747 actual2754 refl747 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check747))

private theorem pair748 : RangePair 748 749 :=
  onePair 748 (pair_covered ret_all_complete scope ranks748 linked (by decide +kernel) 748 22 (by decide)
    rows748 rows2753 actual748 actual2753 refl748 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check748))

private theorem pair749 : RangePair 749 750 :=
  onePair 749 (pair_covered ret_all_complete scope ranks749 linked (by decide +kernel) 749 22 (by decide)
    rows749 rows2752 actual749 actual2752 refl749 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check749))

private theorem pair750 : RangePair 750 751 :=
  onePair 750 (pair_covered ret_all_complete scope ranks750 linked (by decide +kernel) 750 22 (by decide)
    rows750 rows2751 actual750 actual2751 refl750 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check750))

private theorem pair751 : RangePair 751 752 :=
  onePair 751 (pair_covered ret_all_complete scope ranks751 linked (by decide +kernel) 751 22 (by decide)
    rows751 rows2750 actual751 actual2750 refl751 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check751))

private theorem pair752 : RangePair 752 753 :=
  onePair 752 (pair_covered ret_all_complete scope ranks752 linked (by decide +kernel) 752 22 (by decide)
    rows752 rows2749 actual752 actual2749 refl752 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check752))

private theorem pair753 : RangePair 753 754 :=
  onePair 753 (pair_covered ret_all_complete scope ranks753 linked (by decide +kernel) 753 22 (by decide)
    rows753 rows2748 actual753 actual2748 refl753 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check753))

private theorem pair754 : RangePair 754 755 :=
  onePair 754 (pair_covered ret_all_complete scope ranks754 linked (by decide +kernel) 754 22 (by decide)
    rows754 rows2747 actual754 actual2747 refl754 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check754))

theorem complete : RangePair 723 755 := 
  (joinPair (joinPair (joinPair (joinPair (joinPair pair723 pair724) (joinPair pair725 pair726)) (joinPair (joinPair pair727 pair728) (joinPair pair729 pair730))) (joinPair (joinPair (joinPair pair731 pair732) (joinPair pair733 pair734)) (joinPair (joinPair pair735 pair736) (joinPair pair737 pair738)))) (joinPair (joinPair (joinPair (joinPair pair739 pair740) (joinPair pair741 pair742)) (joinPair (joinPair pair743 pair744) (joinPair pair745 pair746))) (joinPair (joinPair (joinPair pair747 pair748) (joinPair pair749 pair750)) (joinPair (joinPair pair751 pair752) (joinPair pair753 pair754)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0723_0755
