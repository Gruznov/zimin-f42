import Zimin.F42.BlockCatalogue.UpperBlocks.B0910_0931.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0910_0931
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk15872 {r : LabelGraph.Row} (h : r ∈ r015872) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk16000 {r : LabelGraph.Row} (h : r ∈ r016000) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk16128 {r : LabelGraph.Row} (h : r ∈ r016128) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk39552 {r : LabelGraph.Row} (h : r ∈ r039552) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39680 {r : LabelGraph.Row} (h : r ∈ r039680) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk39808 {r : LabelGraph.Row} (h : r ∈ r039808) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src910 : rows910 = (r015872.drop 56).take 14 := by decide +kernel
theorem actual910 (r : LabelGraph.Row) (hr : r ∈ rows910) : r ∈ blockRows := by
  rw [src910] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src911 : rows911 = (r015872.drop 70).take 14 := by decide +kernel
theorem actual911 (r : LabelGraph.Row) (hr : r ∈ rows911) : r ∈ blockRows := by
  rw [src911] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src912 : rows912 = (r015872.drop 84).take 14 := by decide +kernel
theorem actual912 (r : LabelGraph.Row) (hr : r ∈ rows912) : r ∈ blockRows := by
  rw [src912] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src913 : rows913 = (r015872.drop 98).take 14 := by decide +kernel
theorem actual913 (r : LabelGraph.Row) (hr : r ∈ rows913) : r ∈ blockRows := by
  rw [src913] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src914 : rows914 = (r015872.drop 112).take 14 := by decide +kernel
theorem actual914 (r : LabelGraph.Row) (hr : r ∈ rows914) : r ∈ blockRows := by
  rw [src914] at hr
  exact chunk15872 (mem_slice rfl hr)

private theorem src915 : rows915 = (r015872.drop 126).take 2 ++ (r016000.drop 0).take 12 := by decide +kernel
theorem actual915 (r : LabelGraph.Row) (hr : r ∈ rows915) : r ∈ blockRows := by
  rw [src915] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk15872 (mem_slice rfl h)) (fun h => chunk16000 (mem_slice rfl h))

private theorem src916 : rows916 = (r016000.drop 12).take 14 := by decide +kernel
theorem actual916 (r : LabelGraph.Row) (hr : r ∈ rows916) : r ∈ blockRows := by
  rw [src916] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src917 : rows917 = (r016000.drop 26).take 14 := by decide +kernel
theorem actual917 (r : LabelGraph.Row) (hr : r ∈ rows917) : r ∈ blockRows := by
  rw [src917] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src918 : rows918 = (r016000.drop 40).take 14 := by decide +kernel
theorem actual918 (r : LabelGraph.Row) (hr : r ∈ rows918) : r ∈ blockRows := by
  rw [src918] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src919 : rows919 = (r016000.drop 54).take 14 := by decide +kernel
theorem actual919 (r : LabelGraph.Row) (hr : r ∈ rows919) : r ∈ blockRows := by
  rw [src919] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src920 : rows920 = (r016000.drop 68).take 14 := by decide +kernel
theorem actual920 (r : LabelGraph.Row) (hr : r ∈ rows920) : r ∈ blockRows := by
  rw [src920] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src921 : rows921 = (r016000.drop 82).take 14 := by decide +kernel
theorem actual921 (r : LabelGraph.Row) (hr : r ∈ rows921) : r ∈ blockRows := by
  rw [src921] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src922 : rows922 = (r016000.drop 96).take 14 := by decide +kernel
theorem actual922 (r : LabelGraph.Row) (hr : r ∈ rows922) : r ∈ blockRows := by
  rw [src922] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src923 : rows923 = (r016000.drop 110).take 14 := by decide +kernel
theorem actual923 (r : LabelGraph.Row) (hr : r ∈ rows923) : r ∈ blockRows := by
  rw [src923] at hr
  exact chunk16000 (mem_slice rfl hr)

private theorem src924 : rows924 = (r016000.drop 124).take 4 ++ (r016128.drop 0).take 10 := by decide +kernel
theorem actual924 (r : LabelGraph.Row) (hr : r ∈ rows924) : r ∈ blockRows := by
  rw [src924] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk16000 (mem_slice rfl h)) (fun h => chunk16128 (mem_slice rfl h))

private theorem src925 : rows925 = (r016128.drop 10).take 14 := by decide +kernel
theorem actual925 (r : LabelGraph.Row) (hr : r ∈ rows925) : r ∈ blockRows := by
  rw [src925] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src926 : rows926 = (r016128.drop 24).take 14 := by decide +kernel
theorem actual926 (r : LabelGraph.Row) (hr : r ∈ rows926) : r ∈ blockRows := by
  rw [src926] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src927 : rows927 = (r016128.drop 38).take 14 := by decide +kernel
theorem actual927 (r : LabelGraph.Row) (hr : r ∈ rows927) : r ∈ blockRows := by
  rw [src927] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src928 : rows928 = (r016128.drop 52).take 14 := by decide +kernel
theorem actual928 (r : LabelGraph.Row) (hr : r ∈ rows928) : r ∈ blockRows := by
  rw [src928] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src929 : rows929 = (r016128.drop 66).take 14 := by decide +kernel
theorem actual929 (r : LabelGraph.Row) (hr : r ∈ rows929) : r ∈ blockRows := by
  rw [src929] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src930 : rows930 = (r016128.drop 80).take 14 := by decide +kernel
theorem actual930 (r : LabelGraph.Row) (hr : r ∈ rows930) : r ∈ blockRows := by
  rw [src930] at hr
  exact chunk16128 (mem_slice rfl hr)

private theorem src2571 : rows2571 = (r039552.drop 40).take 14 := by decide +kernel
theorem actual2571 (r : LabelGraph.Row) (hr : r ∈ rows2571) : r ∈ blockRows := by
  rw [src2571] at hr
  exact chunk39552 (mem_slice rfl hr)

private theorem src2572 : rows2572 = (r039552.drop 54).take 14 := by decide +kernel
theorem actual2572 (r : LabelGraph.Row) (hr : r ∈ rows2572) : r ∈ blockRows := by
  rw [src2572] at hr
  exact chunk39552 (mem_slice rfl hr)

private theorem src2573 : rows2573 = (r039552.drop 68).take 14 := by decide +kernel
theorem actual2573 (r : LabelGraph.Row) (hr : r ∈ rows2573) : r ∈ blockRows := by
  rw [src2573] at hr
  exact chunk39552 (mem_slice rfl hr)

private theorem src2574 : rows2574 = (r039552.drop 82).take 14 := by decide +kernel
theorem actual2574 (r : LabelGraph.Row) (hr : r ∈ rows2574) : r ∈ blockRows := by
  rw [src2574] at hr
  exact chunk39552 (mem_slice rfl hr)

private theorem src2575 : rows2575 = (r039552.drop 96).take 14 := by decide +kernel
theorem actual2575 (r : LabelGraph.Row) (hr : r ∈ rows2575) : r ∈ blockRows := by
  rw [src2575] at hr
  exact chunk39552 (mem_slice rfl hr)

private theorem src2576 : rows2576 = (r039552.drop 110).take 14 := by decide +kernel
theorem actual2576 (r : LabelGraph.Row) (hr : r ∈ rows2576) : r ∈ blockRows := by
  rw [src2576] at hr
  exact chunk39552 (mem_slice rfl hr)

private theorem src2577 : rows2577 = (r039552.drop 124).take 4 ++ (r039680.drop 0).take 10 := by decide +kernel
theorem actual2577 (r : LabelGraph.Row) (hr : r ∈ rows2577) : r ∈ blockRows := by
  rw [src2577] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39552 (mem_slice rfl h)) (fun h => chunk39680 (mem_slice rfl h))

private theorem src2578 : rows2578 = (r039680.drop 10).take 14 := by decide +kernel
theorem actual2578 (r : LabelGraph.Row) (hr : r ∈ rows2578) : r ∈ blockRows := by
  rw [src2578] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2579 : rows2579 = (r039680.drop 24).take 14 := by decide +kernel
theorem actual2579 (r : LabelGraph.Row) (hr : r ∈ rows2579) : r ∈ blockRows := by
  rw [src2579] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2580 : rows2580 = (r039680.drop 38).take 14 := by decide +kernel
theorem actual2580 (r : LabelGraph.Row) (hr : r ∈ rows2580) : r ∈ blockRows := by
  rw [src2580] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2581 : rows2581 = (r039680.drop 52).take 14 := by decide +kernel
theorem actual2581 (r : LabelGraph.Row) (hr : r ∈ rows2581) : r ∈ blockRows := by
  rw [src2581] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2582 : rows2582 = (r039680.drop 66).take 14 := by decide +kernel
theorem actual2582 (r : LabelGraph.Row) (hr : r ∈ rows2582) : r ∈ blockRows := by
  rw [src2582] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2583 : rows2583 = (r039680.drop 80).take 14 := by decide +kernel
theorem actual2583 (r : LabelGraph.Row) (hr : r ∈ rows2583) : r ∈ blockRows := by
  rw [src2583] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2584 : rows2584 = (r039680.drop 94).take 14 := by decide +kernel
theorem actual2584 (r : LabelGraph.Row) (hr : r ∈ rows2584) : r ∈ blockRows := by
  rw [src2584] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2585 : rows2585 = (r039680.drop 108).take 14 := by decide +kernel
theorem actual2585 (r : LabelGraph.Row) (hr : r ∈ rows2585) : r ∈ blockRows := by
  rw [src2585] at hr
  exact chunk39680 (mem_slice rfl hr)

private theorem src2586 : rows2586 = (r039680.drop 122).take 6 ++ (r039808.drop 0).take 8 := by decide +kernel
theorem actual2586 (r : LabelGraph.Row) (hr : r ∈ rows2586) : r ∈ blockRows := by
  rw [src2586] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk39680 (mem_slice rfl h)) (fun h => chunk39808 (mem_slice rfl h))

private theorem src2587 : rows2587 = (r039808.drop 8).take 14 := by decide +kernel
theorem actual2587 (r : LabelGraph.Row) (hr : r ∈ rows2587) : r ∈ blockRows := by
  rw [src2587] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2588 : rows2588 = (r039808.drop 22).take 14 := by decide +kernel
theorem actual2588 (r : LabelGraph.Row) (hr : r ∈ rows2588) : r ∈ blockRows := by
  rw [src2588] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2589 : rows2589 = (r039808.drop 36).take 14 := by decide +kernel
theorem actual2589 (r : LabelGraph.Row) (hr : r ∈ rows2589) : r ∈ blockRows := by
  rw [src2589] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2590 : rows2590 = (r039808.drop 50).take 14 := by decide +kernel
theorem actual2590 (r : LabelGraph.Row) (hr : r ∈ rows2590) : r ∈ blockRows := by
  rw [src2590] at hr
  exact chunk39808 (mem_slice rfl hr)

private theorem src2591 : rows2591 = (r039808.drop 64).take 14 := by decide +kernel
theorem actual2591 (r : LabelGraph.Row) (hr : r ∈ rows2591) : r ∈ blockRows := by
  rw [src2591] at hr
  exact chunk39808 (mem_slice rfl hr)

theorem refl910 : ∀ r ∈ rows910, ∃ q ∈ rows2591, MirrorRow r q :=
  reflectRow_reached rows910 rows2591 (by decide +kernel)

theorem refl911 : ∀ r ∈ rows911, ∃ q ∈ rows2590, MirrorRow r q :=
  reflectRow_reached rows911 rows2590 (by decide +kernel)

theorem refl912 : ∀ r ∈ rows912, ∃ q ∈ rows2589, MirrorRow r q :=
  reflectRow_reached rows912 rows2589 (by decide +kernel)

theorem refl913 : ∀ r ∈ rows913, ∃ q ∈ rows2588, MirrorRow r q :=
  reflectRow_reached rows913 rows2588 (by decide +kernel)

theorem refl914 : ∀ r ∈ rows914, ∃ q ∈ rows2587, MirrorRow r q :=
  reflectRow_reached rows914 rows2587 (by decide +kernel)

theorem refl915 : ∀ r ∈ rows915, ∃ q ∈ rows2586, MirrorRow r q :=
  reflectRow_reached rows915 rows2586 (by decide +kernel)

theorem refl916 : ∀ r ∈ rows916, ∃ q ∈ rows2585, MirrorRow r q :=
  reflectRow_reached rows916 rows2585 (by decide +kernel)

theorem refl917 : ∀ r ∈ rows917, ∃ q ∈ rows2584, MirrorRow r q :=
  reflectRow_reached rows917 rows2584 (by decide +kernel)

theorem refl918 : ∀ r ∈ rows918, ∃ q ∈ rows2583, MirrorRow r q :=
  reflectRow_reached rows918 rows2583 (by decide +kernel)

theorem refl919 : ∀ r ∈ rows919, ∃ q ∈ rows2582, MirrorRow r q :=
  reflectRow_reached rows919 rows2582 (by decide +kernel)

theorem refl920 : ∀ r ∈ rows920, ∃ q ∈ rows2581, MirrorRow r q :=
  reflectRow_reached rows920 rows2581 (by decide +kernel)

theorem refl921 : ∀ r ∈ rows921, ∃ q ∈ rows2580, MirrorRow r q :=
  reflectRow_reached rows921 rows2580 (by decide +kernel)

theorem refl922 : ∀ r ∈ rows922, ∃ q ∈ rows2579, MirrorRow r q :=
  reflectRow_reached rows922 rows2579 (by decide +kernel)

theorem refl923 : ∀ r ∈ rows923, ∃ q ∈ rows2578, MirrorRow r q :=
  reflectRow_reached rows923 rows2578 (by decide +kernel)

theorem refl924 : ∀ r ∈ rows924, ∃ q ∈ rows2577, MirrorRow r q :=
  reflectRow_reached rows924 rows2577 (by decide +kernel)

theorem refl925 : ∀ r ∈ rows925, ∃ q ∈ rows2576, MirrorRow r q :=
  reflectRow_reached rows925 rows2576 (by decide +kernel)

theorem refl926 : ∀ r ∈ rows926, ∃ q ∈ rows2575, MirrorRow r q :=
  reflectRow_reached rows926 rows2575 (by decide +kernel)

theorem refl927 : ∀ r ∈ rows927, ∃ q ∈ rows2574, MirrorRow r q :=
  reflectRow_reached rows927 rows2574 (by decide +kernel)

theorem refl928 : ∀ r ∈ rows928, ∃ q ∈ rows2573, MirrorRow r q :=
  reflectRow_reached rows928 rows2573 (by decide +kernel)

theorem refl929 : ∀ r ∈ rows929, ∃ q ∈ rows2572, MirrorRow r q :=
  reflectRow_reached rows929 rows2572 (by decide +kernel)

theorem refl930 : ∀ r ∈ rows930, ∃ q ∈ rows2571, MirrorRow r q :=
  reflectRow_reached rows930 rows2571 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair910 : RangePair 910 911 :=
  onePair 910 (pair_covered ret_all_complete scope ranks910 linked (by decide +kernel) 910 22 (by decide)
    rows910 rows2591 actual910 actual2591 refl910 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check910))

private theorem pair911 : RangePair 911 912 :=
  onePair 911 (pair_covered ret_all_complete scope ranks911 linked (by decide +kernel) 911 22 (by decide)
    rows911 rows2590 actual911 actual2590 refl911 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check911))

private theorem pair912 : RangePair 912 913 :=
  onePair 912 (pair_covered ret_all_complete scope ranks912 linked (by decide +kernel) 912 22 (by decide)
    rows912 rows2589 actual912 actual2589 refl912 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check912))

private theorem pair913 : RangePair 913 914 :=
  onePair 913 (pair_covered ret_all_complete scope ranks913 linked (by decide +kernel) 913 22 (by decide)
    rows913 rows2588 actual913 actual2588 refl913 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check913))

private theorem pair914 : RangePair 914 915 :=
  onePair 914 (pair_covered ret_all_complete scope ranks914 linked (by decide +kernel) 914 22 (by decide)
    rows914 rows2587 actual914 actual2587 refl914 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check914))

private theorem pair915 : RangePair 915 916 :=
  onePair 915 (pair_covered ret_all_complete scope ranks915 linked (by decide +kernel) 915 22 (by decide)
    rows915 rows2586 actual915 actual2586 refl915 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check915))

private theorem pair916 : RangePair 916 917 :=
  onePair 916 (pair_covered ret_all_complete scope ranks916 linked (by decide +kernel) 916 22 (by decide)
    rows916 rows2585 actual916 actual2585 refl916 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check916))

private theorem pair917 : RangePair 917 918 :=
  onePair 917 (pair_covered ret_all_complete scope ranks917 linked (by decide +kernel) 917 22 (by decide)
    rows917 rows2584 actual917 actual2584 refl917 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check917))

private theorem pair918 : RangePair 918 919 :=
  onePair 918 (pair_covered ret_all_complete scope ranks918 linked (by decide +kernel) 918 22 (by decide)
    rows918 rows2583 actual918 actual2583 refl918 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check918))

private theorem pair919 : RangePair 919 920 :=
  onePair 919 (pair_covered ret_all_complete scope ranks919 linked (by decide +kernel) 919 22 (by decide)
    rows919 rows2582 actual919 actual2582 refl919 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check919))

private theorem pair920 : RangePair 920 921 :=
  onePair 920 (pair_covered ret_all_complete scope ranks920 linked (by decide +kernel) 920 22 (by decide)
    rows920 rows2581 actual920 actual2581 refl920 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check920))

private theorem pair921 : RangePair 921 922 :=
  onePair 921 (pair_covered ret_all_complete scope ranks921 linked (by decide +kernel) 921 22 (by decide)
    rows921 rows2580 actual921 actual2580 refl921 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check921))

private theorem pair922 : RangePair 922 923 :=
  onePair 922 (pair_covered ret_all_complete scope ranks922 linked (by decide +kernel) 922 22 (by decide)
    rows922 rows2579 actual922 actual2579 refl922 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check922))

private theorem pair923 : RangePair 923 924 :=
  onePair 923 (pair_covered ret_all_complete scope ranks923 linked (by decide +kernel) 923 22 (by decide)
    rows923 rows2578 actual923 actual2578 refl923 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check923))

private theorem pair924 : RangePair 924 925 :=
  onePair 924 (pair_covered ret_all_complete scope ranks924 linked (by decide +kernel) 924 22 (by decide)
    rows924 rows2577 actual924 actual2577 refl924 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check924))

private theorem pair925 : RangePair 925 926 :=
  onePair 925 (pair_covered ret_all_complete scope ranks925 linked (by decide +kernel) 925 22 (by decide)
    rows925 rows2576 actual925 actual2576 refl925 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check925))

private theorem pair926 : RangePair 926 927 :=
  onePair 926 (pair_covered ret_all_complete scope ranks926 linked (by decide +kernel) 926 22 (by decide)
    rows926 rows2575 actual926 actual2575 refl926 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check926))

private theorem pair927 : RangePair 927 928 :=
  onePair 927 (pair_covered ret_all_complete scope ranks927 linked (by decide +kernel) 927 22 (by decide)
    rows927 rows2574 actual927 actual2574 refl927 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check927))

private theorem pair928 : RangePair 928 929 :=
  onePair 928 (pair_covered ret_all_complete scope ranks928 linked (by decide +kernel) 928 22 (by decide)
    rows928 rows2573 actual928 actual2573 refl928 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check928))

private theorem pair929 : RangePair 929 930 :=
  onePair 929 (pair_covered ret_all_complete scope ranks929 linked (by decide +kernel) 929 22 (by decide)
    rows929 rows2572 actual929 actual2572 refl929 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check929))

private theorem pair930 : RangePair 930 931 :=
  onePair 930 (pair_covered ret_all_complete scope ranks930 linked (by decide +kernel) 930 22 (by decide)
    rows930 rows2571 actual930 actual2571 refl930 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check930))

theorem complete : RangePair 910 931 := 
  (joinPair (joinPair (joinPair (joinPair pair910 pair911) (joinPair pair912 (joinPair pair913 pair914))) (joinPair (joinPair pair915 pair916) (joinPair pair917 (joinPair pair918 pair919)))) (joinPair (joinPair (joinPair pair920 pair921) (joinPair pair922 (joinPair pair923 pair924))) (joinPair (joinPair pair925 (joinPair pair926 pair927)) (joinPair pair928 (joinPair pair929 pair930)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0910_0931
