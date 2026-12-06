import Zimin.F42.BlockCatalogue.UpperBlocks.B0838_0856.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0838_0856
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk14720 {r : LabelGraph.Row} (h : r ∈ r014720) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14848 {r : LabelGraph.Row} (h : r ∈ r014848) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk14976 {r : LabelGraph.Row} (h : r ∈ r014976) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk40704 {r : LabelGraph.Row} (h : r ∈ r040704) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40832 {r : LabelGraph.Row} (h : r ∈ r040832) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40960 {r : LabelGraph.Row} (h : r ∈ r040960) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src838 : rows838 = (r014720.drop 33).take 23 := by decide +kernel
theorem actual838 (r : LabelGraph.Row) (hr : r ∈ rows838) : r ∈ blockRows := by
  rw [src838] at hr
  exact chunk14720 (mem_slice rfl hr)

private theorem src839 : rows839 = (r014720.drop 56).take 16 := by decide +kernel
theorem actual839 (r : LabelGraph.Row) (hr : r ∈ rows839) : r ∈ blockRows := by
  rw [src839] at hr
  exact chunk14720 (mem_slice rfl hr)

private theorem src840 : rows840 = (r014720.drop 72).take 13 := by decide +kernel
theorem actual840 (r : LabelGraph.Row) (hr : r ∈ rows840) : r ∈ blockRows := by
  rw [src840] at hr
  exact chunk14720 (mem_slice rfl hr)

private theorem src841 : rows841 = (r014720.drop 85).take 23 := by decide +kernel
theorem actual841 (r : LabelGraph.Row) (hr : r ∈ rows841) : r ∈ blockRows := by
  rw [src841] at hr
  exact chunk14720 (mem_slice rfl hr)

private theorem src842 : rows842 = (r014720.drop 108).take 16 := by decide +kernel
theorem actual842 (r : LabelGraph.Row) (hr : r ∈ rows842) : r ∈ blockRows := by
  rw [src842] at hr
  exact chunk14720 (mem_slice rfl hr)

private theorem src843 : rows843 = (r014720.drop 124).take 4 ++ (r014848.drop 0).take 9 := by decide +kernel
theorem actual843 (r : LabelGraph.Row) (hr : r ∈ rows843) : r ∈ blockRows := by
  rw [src843] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14720 (mem_slice rfl h)) (fun h => chunk14848 (mem_slice rfl h))

private theorem src844 : rows844 = (r014848.drop 9).take 23 := by decide +kernel
theorem actual844 (r : LabelGraph.Row) (hr : r ∈ rows844) : r ∈ blockRows := by
  rw [src844] at hr
  exact chunk14848 (mem_slice rfl hr)

private theorem src845 : rows845 = (r014848.drop 32).take 16 := by decide +kernel
theorem actual845 (r : LabelGraph.Row) (hr : r ∈ rows845) : r ∈ blockRows := by
  rw [src845] at hr
  exact chunk14848 (mem_slice rfl hr)

private theorem src846 : rows846 = (r014848.drop 48).take 13 := by decide +kernel
theorem actual846 (r : LabelGraph.Row) (hr : r ∈ rows846) : r ∈ blockRows := by
  rw [src846] at hr
  exact chunk14848 (mem_slice rfl hr)

private theorem src847 : rows847 = (r014848.drop 61).take 23 := by decide +kernel
theorem actual847 (r : LabelGraph.Row) (hr : r ∈ rows847) : r ∈ blockRows := by
  rw [src847] at hr
  exact chunk14848 (mem_slice rfl hr)

private theorem src848 : rows848 = (r014848.drop 84).take 16 := by decide +kernel
theorem actual848 (r : LabelGraph.Row) (hr : r ∈ rows848) : r ∈ blockRows := by
  rw [src848] at hr
  exact chunk14848 (mem_slice rfl hr)

private theorem src849 : rows849 = (r014848.drop 100).take 15 := by decide +kernel
theorem actual849 (r : LabelGraph.Row) (hr : r ∈ rows849) : r ∈ blockRows := by
  rw [src849] at hr
  exact chunk14848 (mem_slice rfl hr)

private theorem src850 : rows850 = (r014848.drop 115).take 13 ++ (r014976.drop 0).take 1 := by decide +kernel
theorem actual850 (r : LabelGraph.Row) (hr : r ∈ rows850) : r ∈ blockRows := by
  rw [src850] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14848 (mem_slice rfl h)) (fun h => chunk14976 (mem_slice rfl h))

private theorem src851 : rows851 = (r014976.drop 1).take 14 := by decide +kernel
theorem actual851 (r : LabelGraph.Row) (hr : r ∈ rows851) : r ∈ blockRows := by
  rw [src851] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src852 : rows852 = (r014976.drop 15).take 14 := by decide +kernel
theorem actual852 (r : LabelGraph.Row) (hr : r ∈ rows852) : r ∈ blockRows := by
  rw [src852] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src853 : rows853 = (r014976.drop 29).take 14 := by decide +kernel
theorem actual853 (r : LabelGraph.Row) (hr : r ∈ rows853) : r ∈ blockRows := by
  rw [src853] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src854 : rows854 = (r014976.drop 43).take 11 := by decide +kernel
theorem actual854 (r : LabelGraph.Row) (hr : r ∈ rows854) : r ∈ blockRows := by
  rw [src854] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src855 : rows855 = (r014976.drop 54).take 14 := by decide +kernel
theorem actual855 (r : LabelGraph.Row) (hr : r ∈ rows855) : r ∈ blockRows := by
  rw [src855] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src2646 : rows2646 = (r040704.drop 66).take 14 := by decide +kernel
theorem actual2646 (r : LabelGraph.Row) (hr : r ∈ rows2646) : r ∈ blockRows := by
  rw [src2646] at hr
  exact chunk40704 (mem_slice rfl hr)

private theorem src2647 : rows2647 = (r040704.drop 80).take 11 := by decide +kernel
theorem actual2647 (r : LabelGraph.Row) (hr : r ∈ rows2647) : r ∈ blockRows := by
  rw [src2647] at hr
  exact chunk40704 (mem_slice rfl hr)

private theorem src2648 : rows2648 = (r040704.drop 91).take 14 := by decide +kernel
theorem actual2648 (r : LabelGraph.Row) (hr : r ∈ rows2648) : r ∈ blockRows := by
  rw [src2648] at hr
  exact chunk40704 (mem_slice rfl hr)

private theorem src2649 : rows2649 = (r040704.drop 105).take 14 := by decide +kernel
theorem actual2649 (r : LabelGraph.Row) (hr : r ∈ rows2649) : r ∈ blockRows := by
  rw [src2649] at hr
  exact chunk40704 (mem_slice rfl hr)

private theorem src2650 : rows2650 = (r040704.drop 119).take 9 ++ (r040832.drop 0).take 5 := by decide +kernel
theorem actual2650 (r : LabelGraph.Row) (hr : r ∈ rows2650) : r ∈ blockRows := by
  rw [src2650] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk40704 (mem_slice rfl h)) (fun h => chunk40832 (mem_slice rfl h))

private theorem src2651 : rows2651 = (r040832.drop 5).take 14 := by decide +kernel
theorem actual2651 (r : LabelGraph.Row) (hr : r ∈ rows2651) : r ∈ blockRows := by
  rw [src2651] at hr
  exact chunk40832 (mem_slice rfl hr)

private theorem src2652 : rows2652 = (r040832.drop 19).take 15 := by decide +kernel
theorem actual2652 (r : LabelGraph.Row) (hr : r ∈ rows2652) : r ∈ blockRows := by
  rw [src2652] at hr
  exact chunk40832 (mem_slice rfl hr)

private theorem src2653 : rows2653 = (r040832.drop 34).take 16 := by decide +kernel
theorem actual2653 (r : LabelGraph.Row) (hr : r ∈ rows2653) : r ∈ blockRows := by
  rw [src2653] at hr
  exact chunk40832 (mem_slice rfl hr)

private theorem src2654 : rows2654 = (r040832.drop 50).take 23 := by decide +kernel
theorem actual2654 (r : LabelGraph.Row) (hr : r ∈ rows2654) : r ∈ blockRows := by
  rw [src2654] at hr
  exact chunk40832 (mem_slice rfl hr)

private theorem src2655 : rows2655 = (r040832.drop 73).take 13 := by decide +kernel
theorem actual2655 (r : LabelGraph.Row) (hr : r ∈ rows2655) : r ∈ blockRows := by
  rw [src2655] at hr
  exact chunk40832 (mem_slice rfl hr)

private theorem src2656 : rows2656 = (r040832.drop 86).take 16 := by decide +kernel
theorem actual2656 (r : LabelGraph.Row) (hr : r ∈ rows2656) : r ∈ blockRows := by
  rw [src2656] at hr
  exact chunk40832 (mem_slice rfl hr)

private theorem src2657 : rows2657 = (r040832.drop 102).take 23 := by decide +kernel
theorem actual2657 (r : LabelGraph.Row) (hr : r ∈ rows2657) : r ∈ blockRows := by
  rw [src2657] at hr
  exact chunk40832 (mem_slice rfl hr)

private theorem src2658 : rows2658 = (r040832.drop 125).take 3 ++ (r040960.drop 0).take 10 := by decide +kernel
theorem actual2658 (r : LabelGraph.Row) (hr : r ∈ rows2658) : r ∈ blockRows := by
  rw [src2658] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk40832 (mem_slice rfl h)) (fun h => chunk40960 (mem_slice rfl h))

private theorem src2659 : rows2659 = (r040960.drop 10).take 16 := by decide +kernel
theorem actual2659 (r : LabelGraph.Row) (hr : r ∈ rows2659) : r ∈ blockRows := by
  rw [src2659] at hr
  exact chunk40960 (mem_slice rfl hr)

private theorem src2660 : rows2660 = (r040960.drop 26).take 23 := by decide +kernel
theorem actual2660 (r : LabelGraph.Row) (hr : r ∈ rows2660) : r ∈ blockRows := by
  rw [src2660] at hr
  exact chunk40960 (mem_slice rfl hr)

private theorem src2661 : rows2661 = (r040960.drop 49).take 13 := by decide +kernel
theorem actual2661 (r : LabelGraph.Row) (hr : r ∈ rows2661) : r ∈ blockRows := by
  rw [src2661] at hr
  exact chunk40960 (mem_slice rfl hr)

private theorem src2662 : rows2662 = (r040960.drop 62).take 16 := by decide +kernel
theorem actual2662 (r : LabelGraph.Row) (hr : r ∈ rows2662) : r ∈ blockRows := by
  rw [src2662] at hr
  exact chunk40960 (mem_slice rfl hr)

private theorem src2663 : rows2663 = (r040960.drop 78).take 23 := by decide +kernel
theorem actual2663 (r : LabelGraph.Row) (hr : r ∈ rows2663) : r ∈ blockRows := by
  rw [src2663] at hr
  exact chunk40960 (mem_slice rfl hr)

theorem refl838 : ∀ r ∈ rows838, ∃ q ∈ rows2663, MirrorRow r q :=
  reflectRow_reached rows838 rows2663 (by decide +kernel)

theorem refl839 : ∀ r ∈ rows839, ∃ q ∈ rows2662, MirrorRow r q :=
  reflectRow_reached rows839 rows2662 (by decide +kernel)

theorem refl840 : ∀ r ∈ rows840, ∃ q ∈ rows2661, MirrorRow r q :=
  reflectRow_reached rows840 rows2661 (by decide +kernel)

theorem refl841 : ∀ r ∈ rows841, ∃ q ∈ rows2660, MirrorRow r q :=
  reflectRow_reached rows841 rows2660 (by decide +kernel)

theorem refl842 : ∀ r ∈ rows842, ∃ q ∈ rows2659, MirrorRow r q :=
  reflectRow_reached rows842 rows2659 (by decide +kernel)

theorem refl843 : ∀ r ∈ rows843, ∃ q ∈ rows2658, MirrorRow r q :=
  reflectRow_reached rows843 rows2658 (by decide +kernel)

theorem refl844 : ∀ r ∈ rows844, ∃ q ∈ rows2657, MirrorRow r q :=
  reflectRow_reached rows844 rows2657 (by decide +kernel)

theorem refl845 : ∀ r ∈ rows845, ∃ q ∈ rows2656, MirrorRow r q :=
  reflectRow_reached rows845 rows2656 (by decide +kernel)

theorem refl846 : ∀ r ∈ rows846, ∃ q ∈ rows2655, MirrorRow r q :=
  reflectRow_reached rows846 rows2655 (by decide +kernel)

theorem refl847 : ∀ r ∈ rows847, ∃ q ∈ rows2654, MirrorRow r q :=
  reflectRow_reached rows847 rows2654 (by decide +kernel)

theorem refl848 : ∀ r ∈ rows848, ∃ q ∈ rows2653, MirrorRow r q :=
  reflectRow_reached rows848 rows2653 (by decide +kernel)

theorem refl849 : ∀ r ∈ rows849, ∃ q ∈ rows2652, MirrorRow r q :=
  reflectRow_reached rows849 rows2652 (by decide +kernel)

theorem refl850 : ∀ r ∈ rows850, ∃ q ∈ rows2651, MirrorRow r q :=
  reflectRow_reached rows850 rows2651 (by decide +kernel)

theorem refl851 : ∀ r ∈ rows851, ∃ q ∈ rows2650, MirrorRow r q :=
  reflectRow_reached rows851 rows2650 (by decide +kernel)

theorem refl852 : ∀ r ∈ rows852, ∃ q ∈ rows2649, MirrorRow r q :=
  reflectRow_reached rows852 rows2649 (by decide +kernel)

theorem refl853 : ∀ r ∈ rows853, ∃ q ∈ rows2648, MirrorRow r q :=
  reflectRow_reached rows853 rows2648 (by decide +kernel)

theorem refl854 : ∀ r ∈ rows854, ∃ q ∈ rows2647, MirrorRow r q :=
  reflectRow_reached rows854 rows2647 (by decide +kernel)

theorem refl855 : ∀ r ∈ rows855, ∃ q ∈ rows2646, MirrorRow r q :=
  reflectRow_reached rows855 rows2646 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair838 : RangePair 838 839 :=
  onePair 838 (pair_covered ret_all_complete scope ranks838 linked (by decide +kernel) 838 22 (by decide)
    rows838 rows2663 actual838 actual2663 refl838 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check838))

private theorem pair839 : RangePair 839 840 :=
  onePair 839 (pair_covered ret_all_complete scope ranks839 linked (by decide +kernel) 839 22 (by decide)
    rows839 rows2662 actual839 actual2662 refl839 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check839))

private theorem pair840 : RangePair 840 841 :=
  onePair 840 (pair_covered ret_all_complete scope ranks840 linked (by decide +kernel) 840 22 (by decide)
    rows840 rows2661 actual840 actual2661 refl840 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check840))

private theorem pair841 : RangePair 841 842 :=
  onePair 841 (pair_covered ret_all_complete scope ranks841 linked (by decide +kernel) 841 22 (by decide)
    rows841 rows2660 actual841 actual2660 refl841 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check841))

private theorem pair842 : RangePair 842 843 :=
  onePair 842 (pair_covered ret_all_complete scope ranks842 linked (by decide +kernel) 842 22 (by decide)
    rows842 rows2659 actual842 actual2659 refl842 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check842))

private theorem pair843 : RangePair 843 844 :=
  onePair 843 (pair_covered ret_all_complete scope ranks843 linked (by decide +kernel) 843 22 (by decide)
    rows843 rows2658 actual843 actual2658 refl843 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check843))

private theorem pair844 : RangePair 844 845 :=
  onePair 844 (pair_covered ret_all_complete scope ranks844 linked (by decide +kernel) 844 22 (by decide)
    rows844 rows2657 actual844 actual2657 refl844 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check844))

private theorem pair845 : RangePair 845 846 :=
  onePair 845 (pair_covered ret_all_complete scope ranks845 linked (by decide +kernel) 845 22 (by decide)
    rows845 rows2656 actual845 actual2656 refl845 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check845))

private theorem pair846 : RangePair 846 847 :=
  onePair 846 (pair_covered ret_all_complete scope ranks846 linked (by decide +kernel) 846 22 (by decide)
    rows846 rows2655 actual846 actual2655 refl846 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check846))

private theorem pair847 : RangePair 847 848 :=
  onePair 847 (pair_covered ret_all_complete scope ranks847 linked (by decide +kernel) 847 22 (by decide)
    rows847 rows2654 actual847 actual2654 refl847 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check847))

private theorem pair848 : RangePair 848 849 :=
  onePair 848 (pair_covered ret_all_complete scope ranks848 linked (by decide +kernel) 848 22 (by decide)
    rows848 rows2653 actual848 actual2653 refl848 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check848))

private theorem pair849 : RangePair 849 850 :=
  onePair 849 (pair_covered ret_all_complete scope ranks849 linked (by decide +kernel) 849 22 (by decide)
    rows849 rows2652 actual849 actual2652 refl849 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check849))

private theorem pair850 : RangePair 850 851 :=
  onePair 850 (pair_covered ret_all_complete scope ranks850 linked (by decide +kernel) 850 22 (by decide)
    rows850 rows2651 actual850 actual2651 refl850 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check850))

private theorem pair851 : RangePair 851 852 :=
  onePair 851 (pair_covered ret_all_complete scope ranks851 linked (by decide +kernel) 851 22 (by decide)
    rows851 rows2650 actual851 actual2650 refl851 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check851))

private theorem pair852 : RangePair 852 853 :=
  onePair 852 (pair_covered ret_all_complete scope ranks852 linked (by decide +kernel) 852 22 (by decide)
    rows852 rows2649 actual852 actual2649 refl852 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check852))

private theorem pair853 : RangePair 853 854 :=
  onePair 853 (pair_covered ret_all_complete scope ranks853 linked (by decide +kernel) 853 22 (by decide)
    rows853 rows2648 actual853 actual2648 refl853 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check853))

private theorem pair854 : RangePair 854 855 :=
  onePair 854 (pair_covered ret_all_complete scope ranks854 linked (by decide +kernel) 854 22 (by decide)
    rows854 rows2647 actual854 actual2647 refl854 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check854))

private theorem pair855 : RangePair 855 856 :=
  onePair 855 (pair_covered ret_all_complete scope ranks855 linked (by decide +kernel) 855 22 (by decide)
    rows855 rows2646 actual855 actual2646 refl855 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check855))

theorem complete : RangePair 838 856 := 
  (joinPair (joinPair (joinPair (joinPair pair838 pair839) (joinPair pair840 pair841)) (joinPair (joinPair pair842 pair843) (joinPair pair844 (joinPair pair845 pair846)))) (joinPair (joinPair (joinPair pair847 pair848) (joinPair pair849 pair850)) (joinPair (joinPair pair851 pair852) (joinPair pair853 (joinPair pair854 pair855)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0838_0856
