import Zimin.F42.BlockCatalogue.UpperBlocks.B0649_0671.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0649_0671
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk12032 {r : LabelGraph.Row} (h : r ∈ r012032) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk12160 {r : LabelGraph.Row} (h : r ∈ r012160) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk12288 {r : LabelGraph.Row} (h : r ∈ r012288) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk43392 {r : LabelGraph.Row} (h : r ∈ r043392) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43520 {r : LabelGraph.Row} (h : r ∈ r043520) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43648 {r : LabelGraph.Row} (h : r ∈ r043648) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src649 : rows649 = (r012032.drop 68).take 12 := by decide +kernel
theorem actual649 (r : LabelGraph.Row) (hr : r ∈ rows649) : r ∈ blockRows := by
  rw [src649] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src650 : rows650 = (r012032.drop 80).take 15 := by decide +kernel
theorem actual650 (r : LabelGraph.Row) (hr : r ∈ rows650) : r ∈ blockRows := by
  rw [src650] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src651 : rows651 = (r012032.drop 95).take 18 := by decide +kernel
theorem actual651 (r : LabelGraph.Row) (hr : r ∈ rows651) : r ∈ blockRows := by
  rw [src651] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src652 : rows652 = (r012032.drop 113).take 12 := by decide +kernel
theorem actual652 (r : LabelGraph.Row) (hr : r ∈ rows652) : r ∈ blockRows := by
  rw [src652] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src653 : rows653 = (r012032.drop 125).take 3 ++ (r012160.drop 0).take 8 := by decide +kernel
theorem actual653 (r : LabelGraph.Row) (hr : r ∈ rows653) : r ∈ blockRows := by
  rw [src653] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk12032 (mem_slice rfl h)) (fun h => chunk12160 (mem_slice rfl h))

private theorem src654 : rows654 = (r012160.drop 8).take 15 := by decide +kernel
theorem actual654 (r : LabelGraph.Row) (hr : r ∈ rows654) : r ∈ blockRows := by
  rw [src654] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src655 : rows655 = (r012160.drop 23).take 15 := by decide +kernel
theorem actual655 (r : LabelGraph.Row) (hr : r ∈ rows655) : r ∈ blockRows := by
  rw [src655] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src656 : rows656 = (r012160.drop 38).take 11 := by decide +kernel
theorem actual656 (r : LabelGraph.Row) (hr : r ∈ rows656) : r ∈ blockRows := by
  rw [src656] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src657 : rows657 = (r012160.drop 49).take 15 := by decide +kernel
theorem actual657 (r : LabelGraph.Row) (hr : r ∈ rows657) : r ∈ blockRows := by
  rw [src657] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src658 : rows658 = (r012160.drop 64).take 18 := by decide +kernel
theorem actual658 (r : LabelGraph.Row) (hr : r ∈ rows658) : r ∈ blockRows := by
  rw [src658] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src659 : rows659 = (r012160.drop 82).take 12 := by decide +kernel
theorem actual659 (r : LabelGraph.Row) (hr : r ∈ rows659) : r ∈ blockRows := by
  rw [src659] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src660 : rows660 = (r012160.drop 94).take 15 := by decide +kernel
theorem actual660 (r : LabelGraph.Row) (hr : r ∈ rows660) : r ∈ blockRows := by
  rw [src660] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src661 : rows661 = (r012160.drop 109).take 18 := by decide +kernel
theorem actual661 (r : LabelGraph.Row) (hr : r ∈ rows661) : r ∈ blockRows := by
  rw [src661] at hr
  exact chunk12160 (mem_slice rfl hr)

private theorem src662 : rows662 = (r012160.drop 127).take 1 ++ (r012288.drop 0).take 11 := by decide +kernel
theorem actual662 (r : LabelGraph.Row) (hr : r ∈ rows662) : r ∈ blockRows := by
  rw [src662] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk12160 (mem_slice rfl h)) (fun h => chunk12288 (mem_slice rfl h))

private theorem src663 : rows663 = (r012288.drop 11).take 11 := by decide +kernel
theorem actual663 (r : LabelGraph.Row) (hr : r ∈ rows663) : r ∈ blockRows := by
  rw [src663] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src664 : rows664 = (r012288.drop 22).take 15 := by decide +kernel
theorem actual664 (r : LabelGraph.Row) (hr : r ∈ rows664) : r ∈ blockRows := by
  rw [src664] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src665 : rows665 = (r012288.drop 37).take 15 := by decide +kernel
theorem actual665 (r : LabelGraph.Row) (hr : r ∈ rows665) : r ∈ blockRows := by
  rw [src665] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src666 : rows666 = (r012288.drop 52).take 11 := by decide +kernel
theorem actual666 (r : LabelGraph.Row) (hr : r ∈ rows666) : r ∈ blockRows := by
  rw [src666] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src667 : rows667 = (r012288.drop 63).take 15 := by decide +kernel
theorem actual667 (r : LabelGraph.Row) (hr : r ∈ rows667) : r ∈ blockRows := by
  rw [src667] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src668 : rows668 = (r012288.drop 78).take 18 := by decide +kernel
theorem actual668 (r : LabelGraph.Row) (hr : r ∈ rows668) : r ∈ blockRows := by
  rw [src668] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src669 : rows669 = (r012288.drop 96).take 12 := by decide +kernel
theorem actual669 (r : LabelGraph.Row) (hr : r ∈ rows669) : r ∈ blockRows := by
  rw [src669] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src670 : rows670 = (r012288.drop 108).take 15 := by decide +kernel
theorem actual670 (r : LabelGraph.Row) (hr : r ∈ rows670) : r ∈ blockRows := by
  rw [src670] at hr
  exact chunk12288 (mem_slice rfl hr)

private theorem src2831 : rows2831 = (r043392.drop 11).take 15 := by decide +kernel
theorem actual2831 (r : LabelGraph.Row) (hr : r ∈ rows2831) : r ∈ blockRows := by
  rw [src2831] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2832 : rows2832 = (r043392.drop 26).take 12 := by decide +kernel
theorem actual2832 (r : LabelGraph.Row) (hr : r ∈ rows2832) : r ∈ blockRows := by
  rw [src2832] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2833 : rows2833 = (r043392.drop 38).take 18 := by decide +kernel
theorem actual2833 (r : LabelGraph.Row) (hr : r ∈ rows2833) : r ∈ blockRows := by
  rw [src2833] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2834 : rows2834 = (r043392.drop 56).take 15 := by decide +kernel
theorem actual2834 (r : LabelGraph.Row) (hr : r ∈ rows2834) : r ∈ blockRows := by
  rw [src2834] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2835 : rows2835 = (r043392.drop 71).take 11 := by decide +kernel
theorem actual2835 (r : LabelGraph.Row) (hr : r ∈ rows2835) : r ∈ blockRows := by
  rw [src2835] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2836 : rows2836 = (r043392.drop 82).take 15 := by decide +kernel
theorem actual2836 (r : LabelGraph.Row) (hr : r ∈ rows2836) : r ∈ blockRows := by
  rw [src2836] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2837 : rows2837 = (r043392.drop 97).take 15 := by decide +kernel
theorem actual2837 (r : LabelGraph.Row) (hr : r ∈ rows2837) : r ∈ blockRows := by
  rw [src2837] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2838 : rows2838 = (r043392.drop 112).take 11 := by decide +kernel
theorem actual2838 (r : LabelGraph.Row) (hr : r ∈ rows2838) : r ∈ blockRows := by
  rw [src2838] at hr
  exact chunk43392 (mem_slice rfl hr)

private theorem src2839 : rows2839 = (r043392.drop 123).take 5 ++ (r043520.drop 0).take 7 := by decide +kernel
theorem actual2839 (r : LabelGraph.Row) (hr : r ∈ rows2839) : r ∈ blockRows := by
  rw [src2839] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43392 (mem_slice rfl h)) (fun h => chunk43520 (mem_slice rfl h))

private theorem src2840 : rows2840 = (r043520.drop 7).take 18 := by decide +kernel
theorem actual2840 (r : LabelGraph.Row) (hr : r ∈ rows2840) : r ∈ blockRows := by
  rw [src2840] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2841 : rows2841 = (r043520.drop 25).take 15 := by decide +kernel
theorem actual2841 (r : LabelGraph.Row) (hr : r ∈ rows2841) : r ∈ blockRows := by
  rw [src2841] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2842 : rows2842 = (r043520.drop 40).take 12 := by decide +kernel
theorem actual2842 (r : LabelGraph.Row) (hr : r ∈ rows2842) : r ∈ blockRows := by
  rw [src2842] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2843 : rows2843 = (r043520.drop 52).take 18 := by decide +kernel
theorem actual2843 (r : LabelGraph.Row) (hr : r ∈ rows2843) : r ∈ blockRows := by
  rw [src2843] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2844 : rows2844 = (r043520.drop 70).take 15 := by decide +kernel
theorem actual2844 (r : LabelGraph.Row) (hr : r ∈ rows2844) : r ∈ blockRows := by
  rw [src2844] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2845 : rows2845 = (r043520.drop 85).take 11 := by decide +kernel
theorem actual2845 (r : LabelGraph.Row) (hr : r ∈ rows2845) : r ∈ blockRows := by
  rw [src2845] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2846 : rows2846 = (r043520.drop 96).take 15 := by decide +kernel
theorem actual2846 (r : LabelGraph.Row) (hr : r ∈ rows2846) : r ∈ blockRows := by
  rw [src2846] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2847 : rows2847 = (r043520.drop 111).take 15 := by decide +kernel
theorem actual2847 (r : LabelGraph.Row) (hr : r ∈ rows2847) : r ∈ blockRows := by
  rw [src2847] at hr
  exact chunk43520 (mem_slice rfl hr)

private theorem src2848 : rows2848 = (r043520.drop 126).take 2 ++ (r043648.drop 0).take 9 := by decide +kernel
theorem actual2848 (r : LabelGraph.Row) (hr : r ∈ rows2848) : r ∈ blockRows := by
  rw [src2848] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43520 (mem_slice rfl h)) (fun h => chunk43648 (mem_slice rfl h))

private theorem src2849 : rows2849 = (r043648.drop 9).take 12 := by decide +kernel
theorem actual2849 (r : LabelGraph.Row) (hr : r ∈ rows2849) : r ∈ blockRows := by
  rw [src2849] at hr
  exact chunk43648 (mem_slice rfl hr)

private theorem src2850 : rows2850 = (r043648.drop 21).take 18 := by decide +kernel
theorem actual2850 (r : LabelGraph.Row) (hr : r ∈ rows2850) : r ∈ blockRows := by
  rw [src2850] at hr
  exact chunk43648 (mem_slice rfl hr)

private theorem src2851 : rows2851 = (r043648.drop 39).take 15 := by decide +kernel
theorem actual2851 (r : LabelGraph.Row) (hr : r ∈ rows2851) : r ∈ blockRows := by
  rw [src2851] at hr
  exact chunk43648 (mem_slice rfl hr)

private theorem src2852 : rows2852 = (r043648.drop 54).take 12 := by decide +kernel
theorem actual2852 (r : LabelGraph.Row) (hr : r ∈ rows2852) : r ∈ blockRows := by
  rw [src2852] at hr
  exact chunk43648 (mem_slice rfl hr)

theorem refl649 : ∀ r ∈ rows649, ∃ q ∈ rows2852, MirrorRow r q :=
  reflectRow_reached rows649 rows2852 (by decide +kernel)

theorem refl650 : ∀ r ∈ rows650, ∃ q ∈ rows2851, MirrorRow r q :=
  reflectRow_reached rows650 rows2851 (by decide +kernel)

theorem refl651 : ∀ r ∈ rows651, ∃ q ∈ rows2850, MirrorRow r q :=
  reflectRow_reached rows651 rows2850 (by decide +kernel)

theorem refl652 : ∀ r ∈ rows652, ∃ q ∈ rows2849, MirrorRow r q :=
  reflectRow_reached rows652 rows2849 (by decide +kernel)

theorem refl653 : ∀ r ∈ rows653, ∃ q ∈ rows2848, MirrorRow r q :=
  reflectRow_reached rows653 rows2848 (by decide +kernel)

theorem refl654 : ∀ r ∈ rows654, ∃ q ∈ rows2847, MirrorRow r q :=
  reflectRow_reached rows654 rows2847 (by decide +kernel)

theorem refl655 : ∀ r ∈ rows655, ∃ q ∈ rows2846, MirrorRow r q :=
  reflectRow_reached rows655 rows2846 (by decide +kernel)

theorem refl656 : ∀ r ∈ rows656, ∃ q ∈ rows2845, MirrorRow r q :=
  reflectRow_reached rows656 rows2845 (by decide +kernel)

theorem refl657 : ∀ r ∈ rows657, ∃ q ∈ rows2844, MirrorRow r q :=
  reflectRow_reached rows657 rows2844 (by decide +kernel)

theorem refl658 : ∀ r ∈ rows658, ∃ q ∈ rows2843, MirrorRow r q :=
  reflectRow_reached rows658 rows2843 (by decide +kernel)

theorem refl659 : ∀ r ∈ rows659, ∃ q ∈ rows2842, MirrorRow r q :=
  reflectRow_reached rows659 rows2842 (by decide +kernel)

theorem refl660 : ∀ r ∈ rows660, ∃ q ∈ rows2841, MirrorRow r q :=
  reflectRow_reached rows660 rows2841 (by decide +kernel)

theorem refl661 : ∀ r ∈ rows661, ∃ q ∈ rows2840, MirrorRow r q :=
  reflectRow_reached rows661 rows2840 (by decide +kernel)

theorem refl662 : ∀ r ∈ rows662, ∃ q ∈ rows2839, MirrorRow r q :=
  reflectRow_reached rows662 rows2839 (by decide +kernel)

theorem refl663 : ∀ r ∈ rows663, ∃ q ∈ rows2838, MirrorRow r q :=
  reflectRow_reached rows663 rows2838 (by decide +kernel)

theorem refl664 : ∀ r ∈ rows664, ∃ q ∈ rows2837, MirrorRow r q :=
  reflectRow_reached rows664 rows2837 (by decide +kernel)

theorem refl665 : ∀ r ∈ rows665, ∃ q ∈ rows2836, MirrorRow r q :=
  reflectRow_reached rows665 rows2836 (by decide +kernel)

theorem refl666 : ∀ r ∈ rows666, ∃ q ∈ rows2835, MirrorRow r q :=
  reflectRow_reached rows666 rows2835 (by decide +kernel)

theorem refl667 : ∀ r ∈ rows667, ∃ q ∈ rows2834, MirrorRow r q :=
  reflectRow_reached rows667 rows2834 (by decide +kernel)

theorem refl668 : ∀ r ∈ rows668, ∃ q ∈ rows2833, MirrorRow r q :=
  reflectRow_reached rows668 rows2833 (by decide +kernel)

theorem refl669 : ∀ r ∈ rows669, ∃ q ∈ rows2832, MirrorRow r q :=
  reflectRow_reached rows669 rows2832 (by decide +kernel)

theorem refl670 : ∀ r ∈ rows670, ∃ q ∈ rows2831, MirrorRow r q :=
  reflectRow_reached rows670 rows2831 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair649 : RangePair 649 650 :=
  onePair 649 (pair_covered ret_all_complete scope ranks649 linked (by decide +kernel) 649 22 (by decide)
    rows649 rows2852 actual649 actual2852 refl649 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check649))

private theorem pair650 : RangePair 650 651 :=
  onePair 650 (pair_covered ret_all_complete scope ranks650 linked (by decide +kernel) 650 22 (by decide)
    rows650 rows2851 actual650 actual2851 refl650 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check650))

private theorem pair651 : RangePair 651 652 :=
  onePair 651 (pair_covered ret_all_complete scope ranks651 linked (by decide +kernel) 651 22 (by decide)
    rows651 rows2850 actual651 actual2850 refl651 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check651))

private theorem pair652 : RangePair 652 653 :=
  onePair 652 (pair_covered ret_all_complete scope ranks652 linked (by decide +kernel) 652 22 (by decide)
    rows652 rows2849 actual652 actual2849 refl652 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check652))

private theorem pair653 : RangePair 653 654 :=
  onePair 653 (pair_covered ret_all_complete scope ranks653 linked (by decide +kernel) 653 22 (by decide)
    rows653 rows2848 actual653 actual2848 refl653 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check653))

private theorem pair654 : RangePair 654 655 :=
  onePair 654 (pair_covered ret_all_complete scope ranks654 linked (by decide +kernel) 654 22 (by decide)
    rows654 rows2847 actual654 actual2847 refl654 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check654))

private theorem pair655 : RangePair 655 656 :=
  onePair 655 (pair_covered ret_all_complete scope ranks655 linked (by decide +kernel) 655 22 (by decide)
    rows655 rows2846 actual655 actual2846 refl655 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check655))

private theorem pair656 : RangePair 656 657 :=
  onePair 656 (pair_covered ret_all_complete scope ranks656 linked (by decide +kernel) 656 22 (by decide)
    rows656 rows2845 actual656 actual2845 refl656 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check656))

private theorem pair657 : RangePair 657 658 :=
  onePair 657 (pair_covered ret_all_complete scope ranks657 linked (by decide +kernel) 657 22 (by decide)
    rows657 rows2844 actual657 actual2844 refl657 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check657))

private theorem pair658 : RangePair 658 659 :=
  onePair 658 (pair_covered ret_all_complete scope ranks658 linked (by decide +kernel) 658 22 (by decide)
    rows658 rows2843 actual658 actual2843 refl658 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check658))

private theorem pair659 : RangePair 659 660 :=
  onePair 659 (pair_covered ret_all_complete scope ranks659 linked (by decide +kernel) 659 22 (by decide)
    rows659 rows2842 actual659 actual2842 refl659 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check659))

private theorem pair660 : RangePair 660 661 :=
  onePair 660 (pair_covered ret_all_complete scope ranks660 linked (by decide +kernel) 660 22 (by decide)
    rows660 rows2841 actual660 actual2841 refl660 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check660))

private theorem pair661 : RangePair 661 662 :=
  onePair 661 (pair_covered ret_all_complete scope ranks661 linked (by decide +kernel) 661 22 (by decide)
    rows661 rows2840 actual661 actual2840 refl661 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check661))

private theorem pair662 : RangePair 662 663 :=
  onePair 662 (pair_covered ret_all_complete scope ranks662 linked (by decide +kernel) 662 22 (by decide)
    rows662 rows2839 actual662 actual2839 refl662 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check662))

private theorem pair663 : RangePair 663 664 :=
  onePair 663 (pair_covered ret_all_complete scope ranks663 linked (by decide +kernel) 663 22 (by decide)
    rows663 rows2838 actual663 actual2838 refl663 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check663))

private theorem pair664 : RangePair 664 665 :=
  onePair 664 (pair_covered ret_all_complete scope ranks664 linked (by decide +kernel) 664 22 (by decide)
    rows664 rows2837 actual664 actual2837 refl664 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check664))

private theorem pair665 : RangePair 665 666 :=
  onePair 665 (pair_covered ret_all_complete scope ranks665 linked (by decide +kernel) 665 22 (by decide)
    rows665 rows2836 actual665 actual2836 refl665 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check665))

private theorem pair666 : RangePair 666 667 :=
  onePair 666 (pair_covered ret_all_complete scope ranks666 linked (by decide +kernel) 666 22 (by decide)
    rows666 rows2835 actual666 actual2835 refl666 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check666))

private theorem pair667 : RangePair 667 668 :=
  onePair 667 (pair_covered ret_all_complete scope ranks667 linked (by decide +kernel) 667 22 (by decide)
    rows667 rows2834 actual667 actual2834 refl667 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check667))

private theorem pair668 : RangePair 668 669 :=
  onePair 668 (pair_covered ret_all_complete scope ranks668 linked (by decide +kernel) 668 22 (by decide)
    rows668 rows2833 actual668 actual2833 refl668 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check668))

private theorem pair669 : RangePair 669 670 :=
  onePair 669 (pair_covered ret_all_complete scope ranks669 linked (by decide +kernel) 669 22 (by decide)
    rows669 rows2832 actual669 actual2832 refl669 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check669))

private theorem pair670 : RangePair 670 671 :=
  onePair 670 (pair_covered ret_all_complete scope ranks670 linked (by decide +kernel) 670 22 (by decide)
    rows670 rows2831 actual670 actual2831 refl670 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check670))

theorem complete : RangePair 649 671 := 
  (joinPair (joinPair (joinPair (joinPair pair649 pair650) (joinPair pair651 (joinPair pair652 pair653))) (joinPair (joinPair pair654 (joinPair pair655 pair656)) (joinPair pair657 (joinPair pair658 pair659)))) (joinPair (joinPair (joinPair pair660 pair661) (joinPair pair662 (joinPair pair663 pair664))) (joinPair (joinPair pair665 (joinPair pair666 pair667)) (joinPair pair668 (joinPair pair669 pair670)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0649_0671
