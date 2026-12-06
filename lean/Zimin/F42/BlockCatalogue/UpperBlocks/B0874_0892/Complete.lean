import Zimin.F42.BlockCatalogue.UpperBlocks.B0874_0892.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0874_0892
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk15232 {r : LabelGraph.Row} (h : r ∈ r015232) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk15360 {r : LabelGraph.Row} (h : r ∈ r015360) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk15488 {r : LabelGraph.Row} (h : r ∈ r015488) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk15616 {r : LabelGraph.Row} (h : r ∈ r015616) : r ∈ blockRows := by
  have hs : r ∈ seg012288 := by
    simp only [seg012288, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))

private theorem chunk40064 {r : LabelGraph.Row} (h : r ∈ r040064) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40192 {r : LabelGraph.Row} (h : r ∈ r040192) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40320 {r : LabelGraph.Row} (h : r ∈ r040320) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem chunk40448 {r : LabelGraph.Row} (h : r ∈ r040448) : r ∈ blockRows := by
  have hs : r ∈ seg036864 := by
    simp only [seg036864, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))

private theorem src874 : rows874 = (r015232.drop 105).take 14 := by decide +kernel
theorem actual874 (r : LabelGraph.Row) (hr : r ∈ rows874) : r ∈ blockRows := by
  rw [src874] at hr
  exact chunk15232 (mem_slice rfl hr)

private theorem src875 : rows875 = (r015232.drop 119).take 9 ++ (r015360.drop 0).take 5 := by decide +kernel
theorem actual875 (r : LabelGraph.Row) (hr : r ∈ rows875) : r ∈ blockRows := by
  rw [src875] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk15232 (mem_slice rfl h)) (fun h => chunk15360 (mem_slice rfl h))

private theorem src876 : rows876 = (r015360.drop 5).take 11 := by decide +kernel
theorem actual876 (r : LabelGraph.Row) (hr : r ∈ rows876) : r ∈ blockRows := by
  rw [src876] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src877 : rows877 = (r015360.drop 16).take 14 := by decide +kernel
theorem actual877 (r : LabelGraph.Row) (hr : r ∈ rows877) : r ∈ blockRows := by
  rw [src877] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src878 : rows878 = (r015360.drop 30).take 14 := by decide +kernel
theorem actual878 (r : LabelGraph.Row) (hr : r ∈ rows878) : r ∈ blockRows := by
  rw [src878] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src879 : rows879 = (r015360.drop 44).take 14 := by decide +kernel
theorem actual879 (r : LabelGraph.Row) (hr : r ∈ rows879) : r ∈ blockRows := by
  rw [src879] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src880 : rows880 = (r015360.drop 58).take 14 := by decide +kernel
theorem actual880 (r : LabelGraph.Row) (hr : r ∈ rows880) : r ∈ blockRows := by
  rw [src880] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src881 : rows881 = (r015360.drop 72).take 15 := by decide +kernel
theorem actual881 (r : LabelGraph.Row) (hr : r ∈ rows881) : r ∈ blockRows := by
  rw [src881] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src882 : rows882 = (r015360.drop 87).take 7 := by decide +kernel
theorem actual882 (r : LabelGraph.Row) (hr : r ∈ rows882) : r ∈ blockRows := by
  rw [src882] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src883 : rows883 = (r015360.drop 94).take 13 := by decide +kernel
theorem actual883 (r : LabelGraph.Row) (hr : r ∈ rows883) : r ∈ blockRows := by
  rw [src883] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src884 : rows884 = (r015360.drop 107).take 21 := by decide +kernel
theorem actual884 (r : LabelGraph.Row) (hr : r ∈ rows884) : r ∈ blockRows := by
  rw [src884] at hr
  exact chunk15360 (mem_slice rfl hr)

private theorem src885 : rows885 = (r015488.drop 0).take 21 := by decide +kernel
theorem actual885 (r : LabelGraph.Row) (hr : r ∈ rows885) : r ∈ blockRows := by
  rw [src885] at hr
  exact chunk15488 (mem_slice rfl hr)

private theorem src886 : rows886 = (r015488.drop 21).take 21 := by decide +kernel
theorem actual886 (r : LabelGraph.Row) (hr : r ∈ rows886) : r ∈ blockRows := by
  rw [src886] at hr
  exact chunk15488 (mem_slice rfl hr)

private theorem src887 : rows887 = (r015488.drop 42).take 21 := by decide +kernel
theorem actual887 (r : LabelGraph.Row) (hr : r ∈ rows887) : r ∈ blockRows := by
  rw [src887] at hr
  exact chunk15488 (mem_slice rfl hr)

private theorem src888 : rows888 = (r015488.drop 63).take 13 := by decide +kernel
theorem actual888 (r : LabelGraph.Row) (hr : r ∈ rows888) : r ∈ blockRows := by
  rw [src888] at hr
  exact chunk15488 (mem_slice rfl hr)

private theorem src889 : rows889 = (r015488.drop 76).take 21 := by decide +kernel
theorem actual889 (r : LabelGraph.Row) (hr : r ∈ rows889) : r ∈ blockRows := by
  rw [src889] at hr
  exact chunk15488 (mem_slice rfl hr)

private theorem src890 : rows890 = (r015488.drop 97).take 21 := by decide +kernel
theorem actual890 (r : LabelGraph.Row) (hr : r ∈ rows890) : r ∈ blockRows := by
  rw [src890] at hr
  exact chunk15488 (mem_slice rfl hr)

private theorem src891 : rows891 = (r015488.drop 118).take 10 ++ (r015616.drop 0).take 11 := by decide +kernel
theorem actual891 (r : LabelGraph.Row) (hr : r ∈ rows891) : r ∈ blockRows := by
  rw [src891] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk15488 (mem_slice rfl h)) (fun h => chunk15616 (mem_slice rfl h))

private theorem src2610 : rows2610 = (r040064.drop 123).take 5 ++ (r040192.drop 0).take 16 := by decide +kernel
theorem actual2610 (r : LabelGraph.Row) (hr : r ∈ rows2610) : r ∈ blockRows := by
  rw [src2610] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk40064 (mem_slice rfl h)) (fun h => chunk40192 (mem_slice rfl h))

private theorem src2611 : rows2611 = (r040192.drop 16).take 21 := by decide +kernel
theorem actual2611 (r : LabelGraph.Row) (hr : r ∈ rows2611) : r ∈ blockRows := by
  rw [src2611] at hr
  exact chunk40192 (mem_slice rfl hr)

private theorem src2612 : rows2612 = (r040192.drop 37).take 21 := by decide +kernel
theorem actual2612 (r : LabelGraph.Row) (hr : r ∈ rows2612) : r ∈ blockRows := by
  rw [src2612] at hr
  exact chunk40192 (mem_slice rfl hr)

private theorem src2613 : rows2613 = (r040192.drop 58).take 13 := by decide +kernel
theorem actual2613 (r : LabelGraph.Row) (hr : r ∈ rows2613) : r ∈ blockRows := by
  rw [src2613] at hr
  exact chunk40192 (mem_slice rfl hr)

private theorem src2614 : rows2614 = (r040192.drop 71).take 21 := by decide +kernel
theorem actual2614 (r : LabelGraph.Row) (hr : r ∈ rows2614) : r ∈ blockRows := by
  rw [src2614] at hr
  exact chunk40192 (mem_slice rfl hr)

private theorem src2615 : rows2615 = (r040192.drop 92).take 21 := by decide +kernel
theorem actual2615 (r : LabelGraph.Row) (hr : r ∈ rows2615) : r ∈ blockRows := by
  rw [src2615] at hr
  exact chunk40192 (mem_slice rfl hr)

private theorem src2616 : rows2616 = (r040192.drop 113).take 15 ++ (r040320.drop 0).take 6 := by decide +kernel
theorem actual2616 (r : LabelGraph.Row) (hr : r ∈ rows2616) : r ∈ blockRows := by
  rw [src2616] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk40192 (mem_slice rfl h)) (fun h => chunk40320 (mem_slice rfl h))

private theorem src2617 : rows2617 = (r040320.drop 6).take 21 := by decide +kernel
theorem actual2617 (r : LabelGraph.Row) (hr : r ∈ rows2617) : r ∈ blockRows := by
  rw [src2617] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2618 : rows2618 = (r040320.drop 27).take 13 := by decide +kernel
theorem actual2618 (r : LabelGraph.Row) (hr : r ∈ rows2618) : r ∈ blockRows := by
  rw [src2618] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2619 : rows2619 = (r040320.drop 40).take 7 := by decide +kernel
theorem actual2619 (r : LabelGraph.Row) (hr : r ∈ rows2619) : r ∈ blockRows := by
  rw [src2619] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2620 : rows2620 = (r040320.drop 47).take 15 := by decide +kernel
theorem actual2620 (r : LabelGraph.Row) (hr : r ∈ rows2620) : r ∈ blockRows := by
  rw [src2620] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2621 : rows2621 = (r040320.drop 62).take 14 := by decide +kernel
theorem actual2621 (r : LabelGraph.Row) (hr : r ∈ rows2621) : r ∈ blockRows := by
  rw [src2621] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2622 : rows2622 = (r040320.drop 76).take 14 := by decide +kernel
theorem actual2622 (r : LabelGraph.Row) (hr : r ∈ rows2622) : r ∈ blockRows := by
  rw [src2622] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2623 : rows2623 = (r040320.drop 90).take 14 := by decide +kernel
theorem actual2623 (r : LabelGraph.Row) (hr : r ∈ rows2623) : r ∈ blockRows := by
  rw [src2623] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2624 : rows2624 = (r040320.drop 104).take 14 := by decide +kernel
theorem actual2624 (r : LabelGraph.Row) (hr : r ∈ rows2624) : r ∈ blockRows := by
  rw [src2624] at hr
  exact chunk40320 (mem_slice rfl hr)

private theorem src2625 : rows2625 = (r040320.drop 118).take 10 ++ (r040448.drop 0).take 1 := by decide +kernel
theorem actual2625 (r : LabelGraph.Row) (hr : r ∈ rows2625) : r ∈ blockRows := by
  rw [src2625] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk40320 (mem_slice rfl h)) (fun h => chunk40448 (mem_slice rfl h))

private theorem src2626 : rows2626 = (r040448.drop 1).take 14 := by decide +kernel
theorem actual2626 (r : LabelGraph.Row) (hr : r ∈ rows2626) : r ∈ blockRows := by
  rw [src2626] at hr
  exact chunk40448 (mem_slice rfl hr)

private theorem src2627 : rows2627 = (r040448.drop 15).take 14 := by decide +kernel
theorem actual2627 (r : LabelGraph.Row) (hr : r ∈ rows2627) : r ∈ blockRows := by
  rw [src2627] at hr
  exact chunk40448 (mem_slice rfl hr)

theorem refl874 : ∀ r ∈ rows874, ∃ q ∈ rows2627, MirrorRow r q :=
  reflectRow_reached rows874 rows2627 (by decide +kernel)

theorem refl875 : ∀ r ∈ rows875, ∃ q ∈ rows2626, MirrorRow r q :=
  reflectRow_reached rows875 rows2626 (by decide +kernel)

theorem refl876 : ∀ r ∈ rows876, ∃ q ∈ rows2625, MirrorRow r q :=
  reflectRow_reached rows876 rows2625 (by decide +kernel)

theorem refl877 : ∀ r ∈ rows877, ∃ q ∈ rows2624, MirrorRow r q :=
  reflectRow_reached rows877 rows2624 (by decide +kernel)

theorem refl878 : ∀ r ∈ rows878, ∃ q ∈ rows2623, MirrorRow r q :=
  reflectRow_reached rows878 rows2623 (by decide +kernel)

theorem refl879 : ∀ r ∈ rows879, ∃ q ∈ rows2622, MirrorRow r q :=
  reflectRow_reached rows879 rows2622 (by decide +kernel)

theorem refl880 : ∀ r ∈ rows880, ∃ q ∈ rows2621, MirrorRow r q :=
  reflectRow_reached rows880 rows2621 (by decide +kernel)

theorem refl881 : ∀ r ∈ rows881, ∃ q ∈ rows2620, MirrorRow r q :=
  reflectRow_reached rows881 rows2620 (by decide +kernel)

theorem refl882 : ∀ r ∈ rows882, ∃ q ∈ rows2619, MirrorRow r q :=
  reflectRow_reached rows882 rows2619 (by decide +kernel)

theorem refl883 : ∀ r ∈ rows883, ∃ q ∈ rows2618, MirrorRow r q :=
  reflectRow_reached rows883 rows2618 (by decide +kernel)

theorem refl884 : ∀ r ∈ rows884, ∃ q ∈ rows2617, MirrorRow r q :=
  reflectRow_reached rows884 rows2617 (by decide +kernel)

theorem refl885 : ∀ r ∈ rows885, ∃ q ∈ rows2616, MirrorRow r q :=
  reflectRow_reached rows885 rows2616 (by decide +kernel)

theorem refl886 : ∀ r ∈ rows886, ∃ q ∈ rows2615, MirrorRow r q :=
  reflectRow_reached rows886 rows2615 (by decide +kernel)

theorem refl887 : ∀ r ∈ rows887, ∃ q ∈ rows2614, MirrorRow r q :=
  reflectRow_reached rows887 rows2614 (by decide +kernel)

theorem refl888 : ∀ r ∈ rows888, ∃ q ∈ rows2613, MirrorRow r q :=
  reflectRow_reached rows888 rows2613 (by decide +kernel)

theorem refl889 : ∀ r ∈ rows889, ∃ q ∈ rows2612, MirrorRow r q :=
  reflectRow_reached rows889 rows2612 (by decide +kernel)

theorem refl890 : ∀ r ∈ rows890, ∃ q ∈ rows2611, MirrorRow r q :=
  reflectRow_reached rows890 rows2611 (by decide +kernel)

theorem refl891 : ∀ r ∈ rows891, ∃ q ∈ rows2610, MirrorRow r q :=
  reflectRow_reached rows891 rows2610 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair874 : RangePair 874 875 :=
  onePair 874 (pair_covered ret_all_complete scope ranks874 linked (by decide +kernel) 874 22 (by decide)
    rows874 rows2627 actual874 actual2627 refl874 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check874))

private theorem pair875 : RangePair 875 876 :=
  onePair 875 (pair_covered ret_all_complete scope ranks875 linked (by decide +kernel) 875 22 (by decide)
    rows875 rows2626 actual875 actual2626 refl875 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check875))

private theorem pair876 : RangePair 876 877 :=
  onePair 876 (pair_covered ret_all_complete scope ranks876 linked (by decide +kernel) 876 22 (by decide)
    rows876 rows2625 actual876 actual2625 refl876 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check876))

private theorem pair877 : RangePair 877 878 :=
  onePair 877 (pair_covered ret_all_complete scope ranks877 linked (by decide +kernel) 877 22 (by decide)
    rows877 rows2624 actual877 actual2624 refl877 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check877))

private theorem pair878 : RangePair 878 879 :=
  onePair 878 (pair_covered ret_all_complete scope ranks878 linked (by decide +kernel) 878 22 (by decide)
    rows878 rows2623 actual878 actual2623 refl878 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check878))

private theorem pair879 : RangePair 879 880 :=
  onePair 879 (pair_covered ret_all_complete scope ranks879 linked (by decide +kernel) 879 22 (by decide)
    rows879 rows2622 actual879 actual2622 refl879 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check879))

private theorem pair880 : RangePair 880 881 :=
  onePair 880 (pair_covered ret_all_complete scope ranks880 linked (by decide +kernel) 880 22 (by decide)
    rows880 rows2621 actual880 actual2621 refl880 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check880))

private theorem pair881 : RangePair 881 882 :=
  onePair 881 (pair_covered ret_all_complete scope ranks881 linked (by decide +kernel) 881 22 (by decide)
    rows881 rows2620 actual881 actual2620 refl881 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check881))

private theorem pair882 : RangePair 882 883 :=
  onePair 882 (pair_covered ret_all_complete scope ranks882 linked (by decide +kernel) 882 22 (by decide)
    rows882 rows2619 actual882 actual2619 refl882 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check882))

private theorem pair883 : RangePair 883 884 :=
  onePair 883 (pair_covered ret_all_complete scope ranks883 linked (by decide +kernel) 883 22 (by decide)
    rows883 rows2618 actual883 actual2618 refl883 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check883))

private theorem pair884 : RangePair 884 885 :=
  onePair 884 (pair_covered ret_all_complete scope ranks884 linked (by decide +kernel) 884 22 (by decide)
    rows884 rows2617 actual884 actual2617 refl884 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check884))

private theorem pair885 : RangePair 885 886 :=
  onePair 885 (pair_covered ret_all_complete scope ranks885 linked (by decide +kernel) 885 22 (by decide)
    rows885 rows2616 actual885 actual2616 refl885 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check885))

private theorem pair886 : RangePair 886 887 :=
  onePair 886 (pair_covered ret_all_complete scope ranks886 linked (by decide +kernel) 886 22 (by decide)
    rows886 rows2615 actual886 actual2615 refl886 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check886))

private theorem pair887 : RangePair 887 888 :=
  onePair 887 (pair_covered ret_all_complete scope ranks887 linked (by decide +kernel) 887 22 (by decide)
    rows887 rows2614 actual887 actual2614 refl887 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check887))

private theorem pair888 : RangePair 888 889 :=
  onePair 888 (pair_covered ret_all_complete scope ranks888 linked (by decide +kernel) 888 22 (by decide)
    rows888 rows2613 actual888 actual2613 refl888 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check888))

private theorem pair889 : RangePair 889 890 :=
  onePair 889 (pair_covered ret_all_complete scope ranks889 linked (by decide +kernel) 889 22 (by decide)
    rows889 rows2612 actual889 actual2612 refl889 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check889))

private theorem pair890 : RangePair 890 891 :=
  onePair 890 (pair_covered ret_all_complete scope ranks890 linked (by decide +kernel) 890 22 (by decide)
    rows890 rows2611 actual890 actual2611 refl890 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check890))

private theorem pair891 : RangePair 891 892 :=
  onePair 891 (pair_covered ret_all_complete scope ranks891 linked (by decide +kernel) 891 22 (by decide)
    rows891 rows2610 actual891 actual2610 refl891 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check891))

theorem complete : RangePair 874 892 := 
  (joinPair (joinPair (joinPair (joinPair pair874 pair875) (joinPair pair876 pair877)) (joinPair (joinPair pair878 pair879) (joinPair pair880 (joinPair pair881 pair882)))) (joinPair (joinPair (joinPair pair883 pair884) (joinPair pair885 pair886)) (joinPair (joinPair pair887 pair888) (joinPair pair889 (joinPair pair890 pair891)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0874_0892
