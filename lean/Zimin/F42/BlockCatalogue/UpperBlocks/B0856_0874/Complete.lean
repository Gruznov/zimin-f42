import Zimin.F42.BlockCatalogue.UpperBlocks.B0856_0874.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0856_0874
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk14976 {r : LabelGraph.Row} (h : r ∈ r014976) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk15104 {r : LabelGraph.Row} (h : r ∈ r015104) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk15232 {r : LabelGraph.Row} (h : r ∈ r015232) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk40448 {r : LabelGraph.Row} (h : r ∈ r040448) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40576 {r : LabelGraph.Row} (h : r ∈ r040576) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40704 {r : LabelGraph.Row} (h : r ∈ r040704) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src856 : rows856 = (r014976.drop 68).take 14 := by decide +kernel
theorem actual856 (r : LabelGraph.Row) (hr : r ∈ rows856) : r ∈ blockRows := by
  rw [src856] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src857 : rows857 = (r014976.drop 82).take 14 := by decide +kernel
theorem actual857 (r : LabelGraph.Row) (hr : r ∈ rows857) : r ∈ blockRows := by
  rw [src857] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src858 : rows858 = (r014976.drop 96).take 14 := by decide +kernel
theorem actual858 (r : LabelGraph.Row) (hr : r ∈ rows858) : r ∈ blockRows := by
  rw [src858] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src859 : rows859 = (r014976.drop 110).take 13 := by decide +kernel
theorem actual859 (r : LabelGraph.Row) (hr : r ∈ rows859) : r ∈ blockRows := by
  rw [src859] at hr
  exact chunk14976 (mem_slice rfl hr)

private theorem src860 : rows860 = (r014976.drop 123).take 5 ++ (r015104.drop 0).take 18 := by decide +kernel
theorem actual860 (r : LabelGraph.Row) (hr : r ∈ rows860) : r ∈ blockRows := by
  rw [src860] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk14976 (mem_slice rfl h)) (fun h => chunk15104 (mem_slice rfl h))

private theorem src861 : rows861 = (r015104.drop 18).take 16 := by decide +kernel
theorem actual861 (r : LabelGraph.Row) (hr : r ∈ rows861) : r ∈ blockRows := by
  rw [src861] at hr
  exact chunk15104 (mem_slice rfl hr)

private theorem src862 : rows862 = (r015104.drop 34).take 13 := by decide +kernel
theorem actual862 (r : LabelGraph.Row) (hr : r ∈ rows862) : r ∈ blockRows := by
  rw [src862] at hr
  exact chunk15104 (mem_slice rfl hr)

private theorem src863 : rows863 = (r015104.drop 47).take 23 := by decide +kernel
theorem actual863 (r : LabelGraph.Row) (hr : r ∈ rows863) : r ∈ blockRows := by
  rw [src863] at hr
  exact chunk15104 (mem_slice rfl hr)

private theorem src864 : rows864 = (r015104.drop 70).take 16 := by decide +kernel
theorem actual864 (r : LabelGraph.Row) (hr : r ∈ rows864) : r ∈ blockRows := by
  rw [src864] at hr
  exact chunk15104 (mem_slice rfl hr)

private theorem src865 : rows865 = (r015104.drop 86).take 13 := by decide +kernel
theorem actual865 (r : LabelGraph.Row) (hr : r ∈ rows865) : r ∈ blockRows := by
  rw [src865] at hr
  exact chunk15104 (mem_slice rfl hr)

private theorem src866 : rows866 = (r015104.drop 99).take 23 := by decide +kernel
theorem actual866 (r : LabelGraph.Row) (hr : r ∈ rows866) : r ∈ blockRows := by
  rw [src866] at hr
  exact chunk15104 (mem_slice rfl hr)

private theorem src867 : rows867 = (r015104.drop 122).take 6 ++ (r015232.drop 0).take 10 := by decide +kernel
theorem actual867 (r : LabelGraph.Row) (hr : r ∈ rows867) : r ∈ blockRows := by
  rw [src867] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk15104 (mem_slice rfl h)) (fun h => chunk15232 (mem_slice rfl h))

private theorem src868 : rows868 = (r015232.drop 10).take 13 := by decide +kernel
theorem actual868 (r : LabelGraph.Row) (hr : r ∈ rows868) : r ∈ blockRows := by
  rw [src868] at hr
  exact chunk15232 (mem_slice rfl hr)

private theorem src869 : rows869 = (r015232.drop 23).take 23 := by decide +kernel
theorem actual869 (r : LabelGraph.Row) (hr : r ∈ rows869) : r ∈ blockRows := by
  rw [src869] at hr
  exact chunk15232 (mem_slice rfl hr)

private theorem src870 : rows870 = (r015232.drop 46).take 16 := by decide +kernel
theorem actual870 (r : LabelGraph.Row) (hr : r ∈ rows870) : r ∈ blockRows := by
  rw [src870] at hr
  exact chunk15232 (mem_slice rfl hr)

private theorem src871 : rows871 = (r015232.drop 62).take 15 := by decide +kernel
theorem actual871 (r : LabelGraph.Row) (hr : r ∈ rows871) : r ∈ blockRows := by
  rw [src871] at hr
  exact chunk15232 (mem_slice rfl hr)

private theorem src872 : rows872 = (r015232.drop 77).take 14 := by decide +kernel
theorem actual872 (r : LabelGraph.Row) (hr : r ∈ rows872) : r ∈ blockRows := by
  rw [src872] at hr
  exact chunk15232 (mem_slice rfl hr)

private theorem src873 : rows873 = (r015232.drop 91).take 14 := by decide +kernel
theorem actual873 (r : LabelGraph.Row) (hr : r ∈ rows873) : r ∈ blockRows := by
  rw [src873] at hr
  exact chunk15232 (mem_slice rfl hr)

private theorem src2628 : rows2628 = (r040448.drop 29).take 14 := by decide +kernel
theorem actual2628 (r : LabelGraph.Row) (hr : r ∈ rows2628) : r ∈ blockRows := by
  rw [src2628] at hr
  exact chunk40448 (mem_slice rfl hr)

private theorem src2629 : rows2629 = (r040448.drop 43).take 14 := by decide +kernel
theorem actual2629 (r : LabelGraph.Row) (hr : r ∈ rows2629) : r ∈ blockRows := by
  rw [src2629] at hr
  exact chunk40448 (mem_slice rfl hr)

private theorem src2630 : rows2630 = (r040448.drop 57).take 15 := by decide +kernel
theorem actual2630 (r : LabelGraph.Row) (hr : r ∈ rows2630) : r ∈ blockRows := by
  rw [src2630] at hr
  exact chunk40448 (mem_slice rfl hr)

private theorem src2631 : rows2631 = (r040448.drop 72).take 16 := by decide +kernel
theorem actual2631 (r : LabelGraph.Row) (hr : r ∈ rows2631) : r ∈ blockRows := by
  rw [src2631] at hr
  exact chunk40448 (mem_slice rfl hr)

private theorem src2632 : rows2632 = (r040448.drop 88).take 23 := by decide +kernel
theorem actual2632 (r : LabelGraph.Row) (hr : r ∈ rows2632) : r ∈ blockRows := by
  rw [src2632] at hr
  exact chunk40448 (mem_slice rfl hr)

private theorem src2633 : rows2633 = (r040448.drop 111).take 13 := by decide +kernel
theorem actual2633 (r : LabelGraph.Row) (hr : r ∈ rows2633) : r ∈ blockRows := by
  rw [src2633] at hr
  exact chunk40448 (mem_slice rfl hr)

private theorem src2634 : rows2634 = (r040448.drop 124).take 4 ++ (r040576.drop 0).take 12 := by decide +kernel
theorem actual2634 (r : LabelGraph.Row) (hr : r ∈ rows2634) : r ∈ blockRows := by
  rw [src2634] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk40448 (mem_slice rfl h)) (fun h => chunk40576 (mem_slice rfl h))

private theorem src2635 : rows2635 = (r040576.drop 12).take 23 := by decide +kernel
theorem actual2635 (r : LabelGraph.Row) (hr : r ∈ rows2635) : r ∈ blockRows := by
  rw [src2635] at hr
  exact chunk40576 (mem_slice rfl hr)

private theorem src2636 : rows2636 = (r040576.drop 35).take 13 := by decide +kernel
theorem actual2636 (r : LabelGraph.Row) (hr : r ∈ rows2636) : r ∈ blockRows := by
  rw [src2636] at hr
  exact chunk40576 (mem_slice rfl hr)

private theorem src2637 : rows2637 = (r040576.drop 48).take 16 := by decide +kernel
theorem actual2637 (r : LabelGraph.Row) (hr : r ∈ rows2637) : r ∈ blockRows := by
  rw [src2637] at hr
  exact chunk40576 (mem_slice rfl hr)

private theorem src2638 : rows2638 = (r040576.drop 64).take 23 := by decide +kernel
theorem actual2638 (r : LabelGraph.Row) (hr : r ∈ rows2638) : r ∈ blockRows := by
  rw [src2638] at hr
  exact chunk40576 (mem_slice rfl hr)

private theorem src2639 : rows2639 = (r040576.drop 87).take 13 := by decide +kernel
theorem actual2639 (r : LabelGraph.Row) (hr : r ∈ rows2639) : r ∈ blockRows := by
  rw [src2639] at hr
  exact chunk40576 (mem_slice rfl hr)

private theorem src2640 : rows2640 = (r040576.drop 100).take 16 := by decide +kernel
theorem actual2640 (r : LabelGraph.Row) (hr : r ∈ rows2640) : r ∈ blockRows := by
  rw [src2640] at hr
  exact chunk40576 (mem_slice rfl hr)

private theorem src2641 : rows2641 = (r040576.drop 116).take 12 ++ (r040704.drop 0).take 11 := by decide +kernel
theorem actual2641 (r : LabelGraph.Row) (hr : r ∈ rows2641) : r ∈ blockRows := by
  rw [src2641] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk40576 (mem_slice rfl h)) (fun h => chunk40704 (mem_slice rfl h))

private theorem src2642 : rows2642 = (r040704.drop 11).take 13 := by decide +kernel
theorem actual2642 (r : LabelGraph.Row) (hr : r ∈ rows2642) : r ∈ blockRows := by
  rw [src2642] at hr
  exact chunk40704 (mem_slice rfl hr)

private theorem src2643 : rows2643 = (r040704.drop 24).take 14 := by decide +kernel
theorem actual2643 (r : LabelGraph.Row) (hr : r ∈ rows2643) : r ∈ blockRows := by
  rw [src2643] at hr
  exact chunk40704 (mem_slice rfl hr)

private theorem src2644 : rows2644 = (r040704.drop 38).take 14 := by decide +kernel
theorem actual2644 (r : LabelGraph.Row) (hr : r ∈ rows2644) : r ∈ blockRows := by
  rw [src2644] at hr
  exact chunk40704 (mem_slice rfl hr)

private theorem src2645 : rows2645 = (r040704.drop 52).take 14 := by decide +kernel
theorem actual2645 (r : LabelGraph.Row) (hr : r ∈ rows2645) : r ∈ blockRows := by
  rw [src2645] at hr
  exact chunk40704 (mem_slice rfl hr)

theorem refl856 : ∀ r ∈ rows856, ∃ q ∈ rows2645, MirrorRow r q :=
  reflectRow_reached rows856 rows2645 (by decide +kernel)

theorem refl857 : ∀ r ∈ rows857, ∃ q ∈ rows2644, MirrorRow r q :=
  reflectRow_reached rows857 rows2644 (by decide +kernel)

theorem refl858 : ∀ r ∈ rows858, ∃ q ∈ rows2643, MirrorRow r q :=
  reflectRow_reached rows858 rows2643 (by decide +kernel)

theorem refl859 : ∀ r ∈ rows859, ∃ q ∈ rows2642, MirrorRow r q :=
  reflectRow_reached rows859 rows2642 (by decide +kernel)

theorem refl860 : ∀ r ∈ rows860, ∃ q ∈ rows2641, MirrorRow r q :=
  reflectRow_reached rows860 rows2641 (by decide +kernel)

theorem refl861 : ∀ r ∈ rows861, ∃ q ∈ rows2640, MirrorRow r q :=
  reflectRow_reached rows861 rows2640 (by decide +kernel)

theorem refl862 : ∀ r ∈ rows862, ∃ q ∈ rows2639, MirrorRow r q :=
  reflectRow_reached rows862 rows2639 (by decide +kernel)

theorem refl863 : ∀ r ∈ rows863, ∃ q ∈ rows2638, MirrorRow r q :=
  reflectRow_reached rows863 rows2638 (by decide +kernel)

theorem refl864 : ∀ r ∈ rows864, ∃ q ∈ rows2637, MirrorRow r q :=
  reflectRow_reached rows864 rows2637 (by decide +kernel)

theorem refl865 : ∀ r ∈ rows865, ∃ q ∈ rows2636, MirrorRow r q :=
  reflectRow_reached rows865 rows2636 (by decide +kernel)

theorem refl866 : ∀ r ∈ rows866, ∃ q ∈ rows2635, MirrorRow r q :=
  reflectRow_reached rows866 rows2635 (by decide +kernel)

theorem refl867 : ∀ r ∈ rows867, ∃ q ∈ rows2634, MirrorRow r q :=
  reflectRow_reached rows867 rows2634 (by decide +kernel)

theorem refl868 : ∀ r ∈ rows868, ∃ q ∈ rows2633, MirrorRow r q :=
  reflectRow_reached rows868 rows2633 (by decide +kernel)

theorem refl869 : ∀ r ∈ rows869, ∃ q ∈ rows2632, MirrorRow r q :=
  reflectRow_reached rows869 rows2632 (by decide +kernel)

theorem refl870 : ∀ r ∈ rows870, ∃ q ∈ rows2631, MirrorRow r q :=
  reflectRow_reached rows870 rows2631 (by decide +kernel)

theorem refl871 : ∀ r ∈ rows871, ∃ q ∈ rows2630, MirrorRow r q :=
  reflectRow_reached rows871 rows2630 (by decide +kernel)

theorem refl872 : ∀ r ∈ rows872, ∃ q ∈ rows2629, MirrorRow r q :=
  reflectRow_reached rows872 rows2629 (by decide +kernel)

theorem refl873 : ∀ r ∈ rows873, ∃ q ∈ rows2628, MirrorRow r q :=
  reflectRow_reached rows873 rows2628 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair856 : RangePair 856 857 :=
  onePair 856 (pair_covered ret_all_complete scope ranks856 linked (by decide +kernel) 856 22 (by decide)
    rows856 rows2645 actual856 actual2645 refl856 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check856))

private theorem pair857 : RangePair 857 858 :=
  onePair 857 (pair_covered ret_all_complete scope ranks857 linked (by decide +kernel) 857 22 (by decide)
    rows857 rows2644 actual857 actual2644 refl857 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check857))

private theorem pair858 : RangePair 858 859 :=
  onePair 858 (pair_covered ret_all_complete scope ranks858 linked (by decide +kernel) 858 22 (by decide)
    rows858 rows2643 actual858 actual2643 refl858 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check858))

private theorem pair859 : RangePair 859 860 :=
  onePair 859 (pair_covered ret_all_complete scope ranks859 linked (by decide +kernel) 859 22 (by decide)
    rows859 rows2642 actual859 actual2642 refl859 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check859))

private theorem pair860 : RangePair 860 861 :=
  onePair 860 (pair_covered ret_all_complete scope ranks860 linked (by decide +kernel) 860 22 (by decide)
    rows860 rows2641 actual860 actual2641 refl860 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check860))

private theorem pair861 : RangePair 861 862 :=
  onePair 861 (pair_covered ret_all_complete scope ranks861 linked (by decide +kernel) 861 22 (by decide)
    rows861 rows2640 actual861 actual2640 refl861 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check861))

private theorem pair862 : RangePair 862 863 :=
  onePair 862 (pair_covered ret_all_complete scope ranks862 linked (by decide +kernel) 862 22 (by decide)
    rows862 rows2639 actual862 actual2639 refl862 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check862))

private theorem pair863 : RangePair 863 864 :=
  onePair 863 (pair_covered ret_all_complete scope ranks863 linked (by decide +kernel) 863 22 (by decide)
    rows863 rows2638 actual863 actual2638 refl863 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check863))

private theorem pair864 : RangePair 864 865 :=
  onePair 864 (pair_covered ret_all_complete scope ranks864 linked (by decide +kernel) 864 22 (by decide)
    rows864 rows2637 actual864 actual2637 refl864 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check864))

private theorem pair865 : RangePair 865 866 :=
  onePair 865 (pair_covered ret_all_complete scope ranks865 linked (by decide +kernel) 865 22 (by decide)
    rows865 rows2636 actual865 actual2636 refl865 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check865))

private theorem pair866 : RangePair 866 867 :=
  onePair 866 (pair_covered ret_all_complete scope ranks866 linked (by decide +kernel) 866 22 (by decide)
    rows866 rows2635 actual866 actual2635 refl866 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check866))

private theorem pair867 : RangePair 867 868 :=
  onePair 867 (pair_covered ret_all_complete scope ranks867 linked (by decide +kernel) 867 22 (by decide)
    rows867 rows2634 actual867 actual2634 refl867 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check867))

private theorem pair868 : RangePair 868 869 :=
  onePair 868 (pair_covered ret_all_complete scope ranks868 linked (by decide +kernel) 868 22 (by decide)
    rows868 rows2633 actual868 actual2633 refl868 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check868))

private theorem pair869 : RangePair 869 870 :=
  onePair 869 (pair_covered ret_all_complete scope ranks869 linked (by decide +kernel) 869 22 (by decide)
    rows869 rows2632 actual869 actual2632 refl869 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check869))

private theorem pair870 : RangePair 870 871 :=
  onePair 870 (pair_covered ret_all_complete scope ranks870 linked (by decide +kernel) 870 22 (by decide)
    rows870 rows2631 actual870 actual2631 refl870 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check870))

private theorem pair871 : RangePair 871 872 :=
  onePair 871 (pair_covered ret_all_complete scope ranks871 linked (by decide +kernel) 871 22 (by decide)
    rows871 rows2630 actual871 actual2630 refl871 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check871))

private theorem pair872 : RangePair 872 873 :=
  onePair 872 (pair_covered ret_all_complete scope ranks872 linked (by decide +kernel) 872 22 (by decide)
    rows872 rows2629 actual872 actual2629 refl872 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check872))

private theorem pair873 : RangePair 873 874 :=
  onePair 873 (pair_covered ret_all_complete scope ranks873 linked (by decide +kernel) 873 22 (by decide)
    rows873 rows2628 actual873 actual2628 refl873 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check873))

theorem complete : RangePair 856 874 := 
  (joinPair (joinPair (joinPair (joinPair pair856 pair857) (joinPair pair858 pair859)) (joinPair (joinPair pair860 pair861) (joinPair pair862 (joinPair pair863 pair864)))) (joinPair (joinPair (joinPair pair865 pair866) (joinPair pair867 pair868)) (joinPair (joinPair pair869 pair870) (joinPair pair871 (joinPair pair872 pair873)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0856_0874
