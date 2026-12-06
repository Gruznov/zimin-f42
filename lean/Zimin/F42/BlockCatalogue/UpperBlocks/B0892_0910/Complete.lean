import Zimin.F42.BlockCatalogue.UpperBlocks.B0892_0910.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0892_0910
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk15616 {r : LabelGraph.Row} (h : r ∈ r015616) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk15744 {r : LabelGraph.Row} (h : r ∈ r015744) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk15872 {r : LabelGraph.Row} (h : r ∈ r015872) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk39808 {r : LabelGraph.Row} (h : r ∈ r039808) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39936 {r : LabelGraph.Row} (h : r ∈ r039936) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40064 {r : LabelGraph.Row} (h : r ∈ r040064) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src892 : rows892 = (r015616.drop 11).take 21 := by decide +kernel
theorem actual892 (r : LabelGraph.Row) (hr : r ∈ rows892) : r ∈ blockRows := by
  rw [src892] at hr
  exact chunk15616 (mem_slice rfl hr)

private theorem src893 : rows893 = (r015616.drop 32).take 13 := by decide +kernel
theorem actual893 (r : LabelGraph.Row) (hr : r ∈ rows893) : r ∈ blockRows := by
  rw [src893] at hr
  exact chunk15616 (mem_slice rfl hr)

private theorem src894 : rows894 = (r015616.drop 45).take 21 := by decide +kernel
theorem actual894 (r : LabelGraph.Row) (hr : r ∈ rows894) : r ∈ blockRows := by
  rw [src894] at hr
  exact chunk15616 (mem_slice rfl hr)

private theorem src895 : rows895 = (r015616.drop 66).take 21 := by decide +kernel
theorem actual895 (r : LabelGraph.Row) (hr : r ∈ rows895) : r ∈ blockRows := by
  rw [src895] at hr
  exact chunk15616 (mem_slice rfl hr)

private theorem src896 : rows896 = (r015616.drop 87).take 21 := by decide +kernel
theorem actual896 (r : LabelGraph.Row) (hr : r ∈ rows896) : r ∈ blockRows := by
  rw [src896] at hr
  exact chunk15616 (mem_slice rfl hr)

private theorem src897 : rows897 = (r015616.drop 108).take 20 ++ (r015744.drop 0).take 1 := by decide +kernel
theorem actual897 (r : LabelGraph.Row) (hr : r ∈ rows897) : r ∈ blockRows := by
  rw [src897] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk15616 (mem_slice rfl h)) (fun h => chunk15744 (mem_slice rfl h))

private theorem src898 : rows898 = (r015744.drop 1).take 13 := by decide +kernel
theorem actual898 (r : LabelGraph.Row) (hr : r ∈ rows898) : r ∈ blockRows := by
  rw [src898] at hr
  exact chunk15744 (mem_slice rfl hr)

private theorem src899 : rows899 = (r015744.drop 14).take 21 := by decide +kernel
theorem actual899 (r : LabelGraph.Row) (hr : r ∈ rows899) : r ∈ blockRows := by
  rw [src899] at hr
  exact chunk15744 (mem_slice rfl hr)

private theorem src900 : rows900 = (r015744.drop 35).take 21 := by decide +kernel
theorem actual900 (r : LabelGraph.Row) (hr : r ∈ rows900) : r ∈ blockRows := by
  rw [src900] at hr
  exact chunk15744 (mem_slice rfl hr)

private theorem src901 : rows901 = (r015744.drop 56).take 21 := by decide +kernel
theorem actual901 (r : LabelGraph.Row) (hr : r ∈ rows901) : r ∈ blockRows := by
  rw [src901] at hr
  exact chunk15744 (mem_slice rfl hr)

private theorem src902 : rows902 = (r015744.drop 77).take 21 := by decide +kernel
theorem actual902 (r : LabelGraph.Row) (hr : r ∈ rows902) : r ∈ blockRows := by
  rw [src902] at hr
  exact chunk15744 (mem_slice rfl hr)

private theorem src903 : rows903 = (r015744.drop 98).take 18 := by decide +kernel
theorem actual903 (r : LabelGraph.Row) (hr : r ∈ rows903) : r ∈ blockRows := by
  rw [src903] at hr
  exact chunk15744 (mem_slice rfl hr)

private theorem src904 : rows904 = (r015744.drop 116).take 10 := by decide +kernel
theorem actual904 (r : LabelGraph.Row) (hr : r ∈ rows904) : r ∈ blockRows := by
  rw [src904] at hr
  exact chunk15744 (mem_slice rfl hr)

private theorem src905 : rows905 = (r015744.drop 126).take 2 ++ (r015872.drop 0).take 8 := by decide +kernel
theorem actual905 (r : LabelGraph.Row) (hr : r ∈ rows905) : r ∈ blockRows := by
  rw [src905] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk15744 (mem_slice rfl h)) (fun h => chunk15872 (mem_slice rfl h))

private theorem src906 : rows906 = (r015872.drop 8).take 10 := by decide +kernel
theorem actual906 (r : LabelGraph.Row) (hr : r ∈ rows906) : r ∈ blockRows := by
  rw [src906] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src907 : rows907 = (r015872.drop 18).take 10 := by decide +kernel
theorem actual907 (r : LabelGraph.Row) (hr : r ∈ rows907) : r ∈ blockRows := by
  rw [src907] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src908 : rows908 = (r015872.drop 28).take 14 := by decide +kernel
theorem actual908 (r : LabelGraph.Row) (hr : r ∈ rows908) : r ∈ blockRows := by
  rw [src908] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src909 : rows909 = (r015872.drop 42).take 14 := by decide +kernel
theorem actual909 (r : LabelGraph.Row) (hr : r ∈ rows909) : r ∈ blockRows := by
  rw [src909] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src2592 : rows2592 = (r039808.drop 78).take 14 := by decide +kernel
theorem actual2592 (r : LabelGraph.Row) (hr : r ∈ rows2592) : r ∈ blockRows := by
  rw [src2592] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2593 : rows2593 = (r039808.drop 92).take 14 := by decide +kernel
theorem actual2593 (r : LabelGraph.Row) (hr : r ∈ rows2593) : r ∈ blockRows := by
  rw [src2593] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2594 : rows2594 = (r039808.drop 106).take 10 := by decide +kernel
theorem actual2594 (r : LabelGraph.Row) (hr : r ∈ rows2594) : r ∈ blockRows := by
  rw [src2594] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2595 : rows2595 = (r039808.drop 116).take 10 := by decide +kernel
theorem actual2595 (r : LabelGraph.Row) (hr : r ∈ rows2595) : r ∈ blockRows := by
  rw [src2595] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2596 : rows2596 = (r039808.drop 126).take 2 ++ (r039936.drop 0).take 8 := by decide +kernel
theorem actual2596 (r : LabelGraph.Row) (hr : r ∈ rows2596) : r ∈ blockRows := by
  rw [src2596] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39808 (mem_slice rfl h)) (fun h => chunk39936 (mem_slice rfl h))

private theorem src2597 : rows2597 = (r039936.drop 8).take 10 := by decide +kernel
theorem actual2597 (r : LabelGraph.Row) (hr : r ∈ rows2597) : r ∈ blockRows := by
  rw [src2597] at hr
  exact chunk39936 (mem_slice rfl hr)

private theorem src2598 : rows2598 = (r039936.drop 18).take 18 := by decide +kernel
theorem actual2598 (r : LabelGraph.Row) (hr : r ∈ rows2598) : r ∈ blockRows := by
  rw [src2598] at hr
  exact chunk39936 (mem_slice rfl hr)

private theorem src2599 : rows2599 = (r039936.drop 36).take 21 := by decide +kernel
theorem actual2599 (r : LabelGraph.Row) (hr : r ∈ rows2599) : r ∈ blockRows := by
  rw [src2599] at hr
  exact chunk39936 (mem_slice rfl hr)

private theorem src2600 : rows2600 = (r039936.drop 57).take 21 := by decide +kernel
theorem actual2600 (r : LabelGraph.Row) (hr : r ∈ rows2600) : r ∈ blockRows := by
  rw [src2600] at hr
  exact chunk39936 (mem_slice rfl hr)

private theorem src2601 : rows2601 = (r039936.drop 78).take 21 := by decide +kernel
theorem actual2601 (r : LabelGraph.Row) (hr : r ∈ rows2601) : r ∈ blockRows := by
  rw [src2601] at hr
  exact chunk39936 (mem_slice rfl hr)

private theorem src2602 : rows2602 = (r039936.drop 99).take 21 := by decide +kernel
theorem actual2602 (r : LabelGraph.Row) (hr : r ∈ rows2602) : r ∈ blockRows := by
  rw [src2602] at hr
  exact chunk39936 (mem_slice rfl hr)

private theorem src2603 : rows2603 = (r039936.drop 120).take 8 ++ (r040064.drop 0).take 5 := by decide +kernel
theorem actual2603 (r : LabelGraph.Row) (hr : r ∈ rows2603) : r ∈ blockRows := by
  rw [src2603] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39936 (mem_slice rfl h)) (fun h => chunk40064 (mem_slice rfl h))

private theorem src2604 : rows2604 = (r040064.drop 5).take 21 := by decide +kernel
theorem actual2604 (r : LabelGraph.Row) (hr : r ∈ rows2604) : r ∈ blockRows := by
  rw [src2604] at hr
  exact chunk40064 (mem_slice rfl hr)

private theorem src2605 : rows2605 = (r040064.drop 26).take 21 := by decide +kernel
theorem actual2605 (r : LabelGraph.Row) (hr : r ∈ rows2605) : r ∈ blockRows := by
  rw [src2605] at hr
  exact chunk40064 (mem_slice rfl hr)

private theorem src2606 : rows2606 = (r040064.drop 47).take 21 := by decide +kernel
theorem actual2606 (r : LabelGraph.Row) (hr : r ∈ rows2606) : r ∈ blockRows := by
  rw [src2606] at hr
  exact chunk40064 (mem_slice rfl hr)

private theorem src2607 : rows2607 = (r040064.drop 68).take 21 := by decide +kernel
theorem actual2607 (r : LabelGraph.Row) (hr : r ∈ rows2607) : r ∈ blockRows := by
  rw [src2607] at hr
  exact chunk40064 (mem_slice rfl hr)

private theorem src2608 : rows2608 = (r040064.drop 89).take 13 := by decide +kernel
theorem actual2608 (r : LabelGraph.Row) (hr : r ∈ rows2608) : r ∈ blockRows := by
  rw [src2608] at hr
  exact chunk40064 (mem_slice rfl hr)

private theorem src2609 : rows2609 = (r040064.drop 102).take 21 := by decide +kernel
theorem actual2609 (r : LabelGraph.Row) (hr : r ∈ rows2609) : r ∈ blockRows := by
  rw [src2609] at hr
  exact chunk40064 (mem_slice rfl hr)

theorem refl892 : ∀ r ∈ rows892, ∃ q ∈ rows2609, MirrorRow r q :=
  reflectRow_reached rows892 rows2609 (by decide +kernel)

theorem refl893 : ∀ r ∈ rows893, ∃ q ∈ rows2608, MirrorRow r q :=
  reflectRow_reached rows893 rows2608 (by decide +kernel)

theorem refl894 : ∀ r ∈ rows894, ∃ q ∈ rows2607, MirrorRow r q :=
  reflectRow_reached rows894 rows2607 (by decide +kernel)

theorem refl895 : ∀ r ∈ rows895, ∃ q ∈ rows2606, MirrorRow r q :=
  reflectRow_reached rows895 rows2606 (by decide +kernel)

theorem refl896 : ∀ r ∈ rows896, ∃ q ∈ rows2605, MirrorRow r q :=
  reflectRow_reached rows896 rows2605 (by decide +kernel)

theorem refl897 : ∀ r ∈ rows897, ∃ q ∈ rows2604, MirrorRow r q :=
  reflectRow_reached rows897 rows2604 (by decide +kernel)

theorem refl898 : ∀ r ∈ rows898, ∃ q ∈ rows2603, MirrorRow r q :=
  reflectRow_reached rows898 rows2603 (by decide +kernel)

theorem refl899 : ∀ r ∈ rows899, ∃ q ∈ rows2602, MirrorRow r q :=
  reflectRow_reached rows899 rows2602 (by decide +kernel)

theorem refl900 : ∀ r ∈ rows900, ∃ q ∈ rows2601, MirrorRow r q :=
  reflectRow_reached rows900 rows2601 (by decide +kernel)

theorem refl901 : ∀ r ∈ rows901, ∃ q ∈ rows2600, MirrorRow r q :=
  reflectRow_reached rows901 rows2600 (by decide +kernel)

theorem refl902 : ∀ r ∈ rows902, ∃ q ∈ rows2599, MirrorRow r q :=
  reflectRow_reached rows902 rows2599 (by decide +kernel)

theorem refl903 : ∀ r ∈ rows903, ∃ q ∈ rows2598, MirrorRow r q :=
  reflectRow_reached rows903 rows2598 (by decide +kernel)

theorem refl904 : ∀ r ∈ rows904, ∃ q ∈ rows2597, MirrorRow r q :=
  reflectRow_reached rows904 rows2597 (by decide +kernel)

theorem refl905 : ∀ r ∈ rows905, ∃ q ∈ rows2596, MirrorRow r q :=
  reflectRow_reached rows905 rows2596 (by decide +kernel)

theorem refl906 : ∀ r ∈ rows906, ∃ q ∈ rows2595, MirrorRow r q :=
  reflectRow_reached rows906 rows2595 (by decide +kernel)

theorem refl907 : ∀ r ∈ rows907, ∃ q ∈ rows2594, MirrorRow r q :=
  reflectRow_reached rows907 rows2594 (by decide +kernel)

theorem refl908 : ∀ r ∈ rows908, ∃ q ∈ rows2593, MirrorRow r q :=
  reflectRow_reached rows908 rows2593 (by decide +kernel)

theorem refl909 : ∀ r ∈ rows909, ∃ q ∈ rows2592, MirrorRow r q :=
  reflectRow_reached rows909 rows2592 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair892 : RangePair 892 893 :=
  onePair 892 (pair_covered ret_all_complete scope ranks892 linked (by decide +kernel) 892 22 (by decide)
    rows892 rows2609 actual892 actual2609 refl892 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check892))

private theorem pair893 : RangePair 893 894 :=
  onePair 893 (pair_covered ret_all_complete scope ranks893 linked (by decide +kernel) 893 22 (by decide)
    rows893 rows2608 actual893 actual2608 refl893 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check893))

private theorem pair894 : RangePair 894 895 :=
  onePair 894 (pair_covered ret_all_complete scope ranks894 linked (by decide +kernel) 894 22 (by decide)
    rows894 rows2607 actual894 actual2607 refl894 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check894))

private theorem pair895 : RangePair 895 896 :=
  onePair 895 (pair_covered ret_all_complete scope ranks895 linked (by decide +kernel) 895 22 (by decide)
    rows895 rows2606 actual895 actual2606 refl895 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check895))

private theorem pair896 : RangePair 896 897 :=
  onePair 896 (pair_covered ret_all_complete scope ranks896 linked (by decide +kernel) 896 22 (by decide)
    rows896 rows2605 actual896 actual2605 refl896 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check896))

private theorem pair897 : RangePair 897 898 :=
  onePair 897 (pair_covered ret_all_complete scope ranks897 linked (by decide +kernel) 897 22 (by decide)
    rows897 rows2604 actual897 actual2604 refl897 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check897))

private theorem pair898 : RangePair 898 899 :=
  onePair 898 (pair_covered ret_all_complete scope ranks898 linked (by decide +kernel) 898 22 (by decide)
    rows898 rows2603 actual898 actual2603 refl898 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check898))

private theorem pair899 : RangePair 899 900 :=
  onePair 899 (pair_covered ret_all_complete scope ranks899 linked (by decide +kernel) 899 22 (by decide)
    rows899 rows2602 actual899 actual2602 refl899 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check899))

private theorem pair900 : RangePair 900 901 :=
  onePair 900 (pair_covered ret_all_complete scope ranks900 linked (by decide +kernel) 900 22 (by decide)
    rows900 rows2601 actual900 actual2601 refl900 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check900))

private theorem pair901 : RangePair 901 902 :=
  onePair 901 (pair_covered ret_all_complete scope ranks901 linked (by decide +kernel) 901 22 (by decide)
    rows901 rows2600 actual901 actual2600 refl901 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check901))

private theorem pair902 : RangePair 902 903 :=
  onePair 902 (pair_covered ret_all_complete scope ranks902 linked (by decide +kernel) 902 22 (by decide)
    rows902 rows2599 actual902 actual2599 refl902 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check902))

private theorem pair903 : RangePair 903 904 :=
  onePair 903 (pair_covered ret_all_complete scope ranks903 linked (by decide +kernel) 903 22 (by decide)
    rows903 rows2598 actual903 actual2598 refl903 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check903))

private theorem pair904 : RangePair 904 905 :=
  onePair 904 (pair_covered ret_all_complete scope ranks904 linked (by decide +kernel) 904 22 (by decide)
    rows904 rows2597 actual904 actual2597 refl904 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check904))

private theorem pair905 : RangePair 905 906 :=
  onePair 905 (pair_covered ret_all_complete scope ranks905 linked (by decide +kernel) 905 22 (by decide)
    rows905 rows2596 actual905 actual2596 refl905 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check905))

private theorem pair906 : RangePair 906 907 :=
  onePair 906 (pair_covered ret_all_complete scope ranks906 linked (by decide +kernel) 906 22 (by decide)
    rows906 rows2595 actual906 actual2595 refl906 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check906))

private theorem pair907 : RangePair 907 908 :=
  onePair 907 (pair_covered ret_all_complete scope ranks907 linked (by decide +kernel) 907 22 (by decide)
    rows907 rows2594 actual907 actual2594 refl907 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check907))

private theorem pair908 : RangePair 908 909 :=
  onePair 908 (pair_covered ret_all_complete scope ranks908 linked (by decide +kernel) 908 22 (by decide)
    rows908 rows2593 actual908 actual2593 refl908 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check908))

private theorem pair909 : RangePair 909 910 :=
  onePair 909 (pair_covered ret_all_complete scope ranks909 linked (by decide +kernel) 909 22 (by decide)
    rows909 rows2592 actual909 actual2592 refl909 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check909))

theorem complete : RangePair 892 910 := 
  (joinPair (joinPair (joinPair (joinPair pair892 pair893) (joinPair pair894 pair895)) (joinPair (joinPair pair896 pair897) (joinPair pair898 (joinPair pair899 pair900)))) (joinPair (joinPair (joinPair pair901 pair902) (joinPair pair903 pair904)) (joinPair (joinPair pair905 pair906) (joinPair pair907 (joinPair pair908 pair909)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0892_0910
