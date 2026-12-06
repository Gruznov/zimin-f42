import Zimin.F42.BlockCatalogue.UpperBlocks.B0819_0838.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0819_0838
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk14336 {r : LabelGraph.Row} (h : r ∈ r014336) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14464 {r : LabelGraph.Row} (h : r ∈ r014464) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14592 {r : LabelGraph.Row} (h : r ∈ r014592) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14720 {r : LabelGraph.Row} (h : r ∈ r014720) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk40960 {r : LabelGraph.Row} (h : r ∈ r040960) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk41088 {r : LabelGraph.Row} (h : r ∈ r041088) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk41216 {r : LabelGraph.Row} (h : r ∈ r041216) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk41344 {r : LabelGraph.Row} (h : r ∈ r041344) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src819 : rows819 = (r014336.drop 123).take 5 ++ (r014464.drop 0).take 18 := by decide +kernel
theorem actual819 (r : LabelGraph.Row) (hr : r ∈ rows819) : r ∈ blockRows := by
  rw [src819] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14336 (mem_slice rfl h)) (fun h => chunk14464 (mem_slice rfl h))

private theorem src820 : rows820 = (r014464.drop 18).take 16 := by decide +kernel
theorem actual820 (r : LabelGraph.Row) (hr : r ∈ rows820) : r ∈ blockRows := by
  rw [src820] at hr
  exact chunk14464 (mem_slice rfl hr)

private theorem src821 : rows821 = (r014464.drop 34).take 13 := by decide +kernel
theorem actual821 (r : LabelGraph.Row) (hr : r ∈ rows821) : r ∈ blockRows := by
  rw [src821] at hr
  exact chunk14464 (mem_slice rfl hr)

private theorem src822 : rows822 = (r014464.drop 47).take 23 := by decide +kernel
theorem actual822 (r : LabelGraph.Row) (hr : r ∈ rows822) : r ∈ blockRows := by
  rw [src822] at hr
  exact chunk14464 (mem_slice rfl hr)

private theorem src823 : rows823 = (r014464.drop 70).take 16 := by decide +kernel
theorem actual823 (r : LabelGraph.Row) (hr : r ∈ rows823) : r ∈ blockRows := by
  rw [src823] at hr
  exact chunk14464 (mem_slice rfl hr)

private theorem src824 : rows824 = (r014464.drop 86).take 13 := by decide +kernel
theorem actual824 (r : LabelGraph.Row) (hr : r ∈ rows824) : r ∈ blockRows := by
  rw [src824] at hr
  exact chunk14464 (mem_slice rfl hr)

private theorem src825 : rows825 = (r014464.drop 99).take 23 := by decide +kernel
theorem actual825 (r : LabelGraph.Row) (hr : r ∈ rows825) : r ∈ blockRows := by
  rw [src825] at hr
  exact chunk14464 (mem_slice rfl hr)

private theorem src826 : rows826 = (r014464.drop 122).take 6 ++ (r014592.drop 0).take 10 := by decide +kernel
theorem actual826 (r : LabelGraph.Row) (hr : r ∈ rows826) : r ∈ blockRows := by
  rw [src826] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14464 (mem_slice rfl h)) (fun h => chunk14592 (mem_slice rfl h))

private theorem src827 : rows827 = (r014592.drop 10).take 15 := by decide +kernel
theorem actual827 (r : LabelGraph.Row) (hr : r ∈ rows827) : r ∈ blockRows := by
  rw [src827] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src828 : rows828 = (r014592.drop 25).take 14 := by decide +kernel
theorem actual828 (r : LabelGraph.Row) (hr : r ∈ rows828) : r ∈ blockRows := by
  rw [src828] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src829 : rows829 = (r014592.drop 39).take 14 := by decide +kernel
theorem actual829 (r : LabelGraph.Row) (hr : r ∈ rows829) : r ∈ blockRows := by
  rw [src829] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src830 : rows830 = (r014592.drop 53).take 14 := by decide +kernel
theorem actual830 (r : LabelGraph.Row) (hr : r ∈ rows830) : r ∈ blockRows := by
  rw [src830] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src831 : rows831 = (r014592.drop 67).take 14 := by decide +kernel
theorem actual831 (r : LabelGraph.Row) (hr : r ∈ rows831) : r ∈ blockRows := by
  rw [src831] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src832 : rows832 = (r014592.drop 81).take 11 := by decide +kernel
theorem actual832 (r : LabelGraph.Row) (hr : r ∈ rows832) : r ∈ blockRows := by
  rw [src832] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src833 : rows833 = (r014592.drop 92).take 14 := by decide +kernel
theorem actual833 (r : LabelGraph.Row) (hr : r ∈ rows833) : r ∈ blockRows := by
  rw [src833] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src834 : rows834 = (r014592.drop 106).take 14 := by decide +kernel
theorem actual834 (r : LabelGraph.Row) (hr : r ∈ rows834) : r ∈ blockRows := by
  rw [src834] at hr
  exact chunk14592 (mem_slice rfl hr)

private theorem src835 : rows835 = (r014592.drop 120).take 8 ++ (r014720.drop 0).take 6 := by decide +kernel
theorem actual835 (r : LabelGraph.Row) (hr : r ∈ rows835) : r ∈ blockRows := by
  rw [src835] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14592 (mem_slice rfl h)) (fun h => chunk14720 (mem_slice rfl h))

private theorem src836 : rows836 = (r014720.drop 6).take 14 := by decide +kernel
theorem actual836 (r : LabelGraph.Row) (hr : r ∈ rows836) : r ∈ blockRows := by
  rw [src836] at hr
  exact chunk14720 (mem_slice rfl hr)

private theorem src837 : rows837 = (r014720.drop 20).take 13 := by decide +kernel
theorem actual837 (r : LabelGraph.Row) (hr : r ∈ rows837) : r ∈ blockRows := by
  rw [src837] at hr
  exact chunk14720 (mem_slice rfl hr)

private theorem src2664 : rows2664 = (r040960.drop 101).take 13 := by decide +kernel
theorem actual2664 (r : LabelGraph.Row) (hr : r ∈ rows2664) : r ∈ blockRows := by
  rw [src2664] at hr
  exact chunk40960 (mem_slice rfl hr)

private theorem src2665 : rows2665 = (r040960.drop 114).take 14 := by decide +kernel
theorem actual2665 (r : LabelGraph.Row) (hr : r ∈ rows2665) : r ∈ blockRows := by
  rw [src2665] at hr
  exact chunk40960 (mem_slice rfl hr)

private theorem src2666 : rows2666 = (r041088.drop 0).take 14 := by decide +kernel
theorem actual2666 (r : LabelGraph.Row) (hr : r ∈ rows2666) : r ∈ blockRows := by
  rw [src2666] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2667 : rows2667 = (r041088.drop 14).take 14 := by decide +kernel
theorem actual2667 (r : LabelGraph.Row) (hr : r ∈ rows2667) : r ∈ blockRows := by
  rw [src2667] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2668 : rows2668 = (r041088.drop 28).take 14 := by decide +kernel
theorem actual2668 (r : LabelGraph.Row) (hr : r ∈ rows2668) : r ∈ blockRows := by
  rw [src2668] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2669 : rows2669 = (r041088.drop 42).take 11 := by decide +kernel
theorem actual2669 (r : LabelGraph.Row) (hr : r ∈ rows2669) : r ∈ blockRows := by
  rw [src2669] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2670 : rows2670 = (r041088.drop 53).take 14 := by decide +kernel
theorem actual2670 (r : LabelGraph.Row) (hr : r ∈ rows2670) : r ∈ blockRows := by
  rw [src2670] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2671 : rows2671 = (r041088.drop 67).take 14 := by decide +kernel
theorem actual2671 (r : LabelGraph.Row) (hr : r ∈ rows2671) : r ∈ blockRows := by
  rw [src2671] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2672 : rows2672 = (r041088.drop 81).take 14 := by decide +kernel
theorem actual2672 (r : LabelGraph.Row) (hr : r ∈ rows2672) : r ∈ blockRows := by
  rw [src2672] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2673 : rows2673 = (r041088.drop 95).take 14 := by decide +kernel
theorem actual2673 (r : LabelGraph.Row) (hr : r ∈ rows2673) : r ∈ blockRows := by
  rw [src2673] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2674 : rows2674 = (r041088.drop 109).take 15 := by decide +kernel
theorem actual2674 (r : LabelGraph.Row) (hr : r ∈ rows2674) : r ∈ blockRows := by
  rw [src2674] at hr
  exact chunk41088 (mem_slice rfl hr)

private theorem src2675 : rows2675 = (r041088.drop 124).take 4 ++ (r041216.drop 0).take 12 := by decide +kernel
theorem actual2675 (r : LabelGraph.Row) (hr : r ∈ rows2675) : r ∈ blockRows := by
  rw [src2675] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk41088 (mem_slice rfl h)) (fun h => chunk41216 (mem_slice rfl h))

private theorem src2676 : rows2676 = (r041216.drop 12).take 23 := by decide +kernel
theorem actual2676 (r : LabelGraph.Row) (hr : r ∈ rows2676) : r ∈ blockRows := by
  rw [src2676] at hr
  exact chunk41216 (mem_slice rfl hr)

private theorem src2677 : rows2677 = (r041216.drop 35).take 13 := by decide +kernel
theorem actual2677 (r : LabelGraph.Row) (hr : r ∈ rows2677) : r ∈ blockRows := by
  rw [src2677] at hr
  exact chunk41216 (mem_slice rfl hr)

private theorem src2678 : rows2678 = (r041216.drop 48).take 16 := by decide +kernel
theorem actual2678 (r : LabelGraph.Row) (hr : r ∈ rows2678) : r ∈ blockRows := by
  rw [src2678] at hr
  exact chunk41216 (mem_slice rfl hr)

private theorem src2679 : rows2679 = (r041216.drop 64).take 23 := by decide +kernel
theorem actual2679 (r : LabelGraph.Row) (hr : r ∈ rows2679) : r ∈ blockRows := by
  rw [src2679] at hr
  exact chunk41216 (mem_slice rfl hr)

private theorem src2680 : rows2680 = (r041216.drop 87).take 13 := by decide +kernel
theorem actual2680 (r : LabelGraph.Row) (hr : r ∈ rows2680) : r ∈ blockRows := by
  rw [src2680] at hr
  exact chunk41216 (mem_slice rfl hr)

private theorem src2681 : rows2681 = (r041216.drop 100).take 16 := by decide +kernel
theorem actual2681 (r : LabelGraph.Row) (hr : r ∈ rows2681) : r ∈ blockRows := by
  rw [src2681] at hr
  exact chunk41216 (mem_slice rfl hr)

private theorem src2682 : rows2682 = (r041216.drop 116).take 12 ++ (r041344.drop 0).take 11 := by decide +kernel
theorem actual2682 (r : LabelGraph.Row) (hr : r ∈ rows2682) : r ∈ blockRows := by
  rw [src2682] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk41216 (mem_slice rfl h)) (fun h => chunk41344 (mem_slice rfl h))

theorem refl819 : ∀ r ∈ rows819, ∃ q ∈ rows2682, MirrorRow r q :=
  reflectRow_reached rows819 rows2682 (by decide +kernel)

theorem refl820 : ∀ r ∈ rows820, ∃ q ∈ rows2681, MirrorRow r q :=
  reflectRow_reached rows820 rows2681 (by decide +kernel)

theorem refl821 : ∀ r ∈ rows821, ∃ q ∈ rows2680, MirrorRow r q :=
  reflectRow_reached rows821 rows2680 (by decide +kernel)

theorem refl822 : ∀ r ∈ rows822, ∃ q ∈ rows2679, MirrorRow r q :=
  reflectRow_reached rows822 rows2679 (by decide +kernel)

theorem refl823 : ∀ r ∈ rows823, ∃ q ∈ rows2678, MirrorRow r q :=
  reflectRow_reached rows823 rows2678 (by decide +kernel)

theorem refl824 : ∀ r ∈ rows824, ∃ q ∈ rows2677, MirrorRow r q :=
  reflectRow_reached rows824 rows2677 (by decide +kernel)

theorem refl825 : ∀ r ∈ rows825, ∃ q ∈ rows2676, MirrorRow r q :=
  reflectRow_reached rows825 rows2676 (by decide +kernel)

theorem refl826 : ∀ r ∈ rows826, ∃ q ∈ rows2675, MirrorRow r q :=
  reflectRow_reached rows826 rows2675 (by decide +kernel)

theorem refl827 : ∀ r ∈ rows827, ∃ q ∈ rows2674, MirrorRow r q :=
  reflectRow_reached rows827 rows2674 (by decide +kernel)

theorem refl828 : ∀ r ∈ rows828, ∃ q ∈ rows2673, MirrorRow r q :=
  reflectRow_reached rows828 rows2673 (by decide +kernel)

theorem refl829 : ∀ r ∈ rows829, ∃ q ∈ rows2672, MirrorRow r q :=
  reflectRow_reached rows829 rows2672 (by decide +kernel)

theorem refl830 : ∀ r ∈ rows830, ∃ q ∈ rows2671, MirrorRow r q :=
  reflectRow_reached rows830 rows2671 (by decide +kernel)

theorem refl831 : ∀ r ∈ rows831, ∃ q ∈ rows2670, MirrorRow r q :=
  reflectRow_reached rows831 rows2670 (by decide +kernel)

theorem refl832 : ∀ r ∈ rows832, ∃ q ∈ rows2669, MirrorRow r q :=
  reflectRow_reached rows832 rows2669 (by decide +kernel)

theorem refl833 : ∀ r ∈ rows833, ∃ q ∈ rows2668, MirrorRow r q :=
  reflectRow_reached rows833 rows2668 (by decide +kernel)

theorem refl834 : ∀ r ∈ rows834, ∃ q ∈ rows2667, MirrorRow r q :=
  reflectRow_reached rows834 rows2667 (by decide +kernel)

theorem refl835 : ∀ r ∈ rows835, ∃ q ∈ rows2666, MirrorRow r q :=
  reflectRow_reached rows835 rows2666 (by decide +kernel)

theorem refl836 : ∀ r ∈ rows836, ∃ q ∈ rows2665, MirrorRow r q :=
  reflectRow_reached rows836 rows2665 (by decide +kernel)

theorem refl837 : ∀ r ∈ rows837, ∃ q ∈ rows2664, MirrorRow r q :=
  reflectRow_reached rows837 rows2664 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair819 : RangePair 819 820 :=
  onePair 819 (pair_covered ret_all_complete scope ranks819 linked (by decide +kernel) 819 22 (by decide)
    rows819 rows2682 actual819 actual2682 refl819 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check819))

private theorem pair820 : RangePair 820 821 :=
  onePair 820 (pair_covered ret_all_complete scope ranks820 linked (by decide +kernel) 820 22 (by decide)
    rows820 rows2681 actual820 actual2681 refl820 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check820))

private theorem pair821 : RangePair 821 822 :=
  onePair 821 (pair_covered ret_all_complete scope ranks821 linked (by decide +kernel) 821 22 (by decide)
    rows821 rows2680 actual821 actual2680 refl821 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check821))

private theorem pair822 : RangePair 822 823 :=
  onePair 822 (pair_covered ret_all_complete scope ranks822 linked (by decide +kernel) 822 22 (by decide)
    rows822 rows2679 actual822 actual2679 refl822 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check822))

private theorem pair823 : RangePair 823 824 :=
  onePair 823 (pair_covered ret_all_complete scope ranks823 linked (by decide +kernel) 823 22 (by decide)
    rows823 rows2678 actual823 actual2678 refl823 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check823))

private theorem pair824 : RangePair 824 825 :=
  onePair 824 (pair_covered ret_all_complete scope ranks824 linked (by decide +kernel) 824 22 (by decide)
    rows824 rows2677 actual824 actual2677 refl824 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check824))

private theorem pair825 : RangePair 825 826 :=
  onePair 825 (pair_covered ret_all_complete scope ranks825 linked (by decide +kernel) 825 22 (by decide)
    rows825 rows2676 actual825 actual2676 refl825 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check825))

private theorem pair826 : RangePair 826 827 :=
  onePair 826 (pair_covered ret_all_complete scope ranks826 linked (by decide +kernel) 826 22 (by decide)
    rows826 rows2675 actual826 actual2675 refl826 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check826))

private theorem pair827 : RangePair 827 828 :=
  onePair 827 (pair_covered ret_all_complete scope ranks827 linked (by decide +kernel) 827 22 (by decide)
    rows827 rows2674 actual827 actual2674 refl827 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check827))

private theorem pair828 : RangePair 828 829 :=
  onePair 828 (pair_covered ret_all_complete scope ranks828 linked (by decide +kernel) 828 22 (by decide)
    rows828 rows2673 actual828 actual2673 refl828 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check828))

private theorem pair829 : RangePair 829 830 :=
  onePair 829 (pair_covered ret_all_complete scope ranks829 linked (by decide +kernel) 829 22 (by decide)
    rows829 rows2672 actual829 actual2672 refl829 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check829))

private theorem pair830 : RangePair 830 831 :=
  onePair 830 (pair_covered ret_all_complete scope ranks830 linked (by decide +kernel) 830 22 (by decide)
    rows830 rows2671 actual830 actual2671 refl830 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check830))

private theorem pair831 : RangePair 831 832 :=
  onePair 831 (pair_covered ret_all_complete scope ranks831 linked (by decide +kernel) 831 22 (by decide)
    rows831 rows2670 actual831 actual2670 refl831 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check831))

private theorem pair832 : RangePair 832 833 :=
  onePair 832 (pair_covered ret_all_complete scope ranks832 linked (by decide +kernel) 832 22 (by decide)
    rows832 rows2669 actual832 actual2669 refl832 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check832))

private theorem pair833 : RangePair 833 834 :=
  onePair 833 (pair_covered ret_all_complete scope ranks833 linked (by decide +kernel) 833 22 (by decide)
    rows833 rows2668 actual833 actual2668 refl833 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check833))

private theorem pair834 : RangePair 834 835 :=
  onePair 834 (pair_covered ret_all_complete scope ranks834 linked (by decide +kernel) 834 22 (by decide)
    rows834 rows2667 actual834 actual2667 refl834 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check834))

private theorem pair835 : RangePair 835 836 :=
  onePair 835 (pair_covered ret_all_complete scope ranks835 linked (by decide +kernel) 835 22 (by decide)
    rows835 rows2666 actual835 actual2666 refl835 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check835))

private theorem pair836 : RangePair 836 837 :=
  onePair 836 (pair_covered ret_all_complete scope ranks836 linked (by decide +kernel) 836 22 (by decide)
    rows836 rows2665 actual836 actual2665 refl836 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check836))

private theorem pair837 : RangePair 837 838 :=
  onePair 837 (pair_covered ret_all_complete scope ranks837 linked (by decide +kernel) 837 22 (by decide)
    rows837 rows2664 actual837 actual2664 refl837 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check837))

theorem complete : RangePair 819 838 := 
  (joinPair (joinPair (joinPair (joinPair pair819 pair820) (joinPair pair821 pair822)) (joinPair (joinPair pair823 pair824) (joinPair pair825 (joinPair pair826 pair827)))) (joinPair (joinPair (joinPair pair828 pair829) (joinPair pair830 (joinPair pair831 pair832))) (joinPair (joinPair pair833 pair834) (joinPair pair835 (joinPair pair836 pair837)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0819_0838
