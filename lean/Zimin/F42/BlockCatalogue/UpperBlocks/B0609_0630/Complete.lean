import Zimin.F42.BlockCatalogue.UpperBlocks.B0609_0630.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0609_0630
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk11520 {r : LabelGraph.Row} (h : r ∈ r011520) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11648 {r : LabelGraph.Row} (h : r ∈ r011648) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11776 {r : LabelGraph.Row} (h : r ∈ r011776) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk43904 {r : LabelGraph.Row} (h : r ∈ r043904) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44032 {r : LabelGraph.Row} (h : r ∈ r044032) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk44160 {r : LabelGraph.Row} (h : r ∈ r044160) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src609 : rows609 = (r011520.drop 14).take 12 := by decide +kernel
theorem actual609 (r : LabelGraph.Row) (hr : r ∈ rows609) : r ∈ blockRows := by
  rw [src609] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src610 : rows610 = (r011520.drop 26).take 11 := by decide +kernel
theorem actual610 (r : LabelGraph.Row) (hr : r ∈ rows610) : r ∈ blockRows := by
  rw [src610] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src611 : rows611 = (r011520.drop 37).take 15 := by decide +kernel
theorem actual611 (r : LabelGraph.Row) (hr : r ∈ rows611) : r ∈ blockRows := by
  rw [src611] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src612 : rows612 = (r011520.drop 52).take 7 := by decide +kernel
theorem actual612 (r : LabelGraph.Row) (hr : r ∈ rows612) : r ∈ blockRows := by
  rw [src612] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src613 : rows613 = (r011520.drop 59).take 17 := by decide +kernel
theorem actual613 (r : LabelGraph.Row) (hr : r ∈ rows613) : r ∈ blockRows := by
  rw [src613] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src614 : rows614 = (r011520.drop 76).take 12 := by decide +kernel
theorem actual614 (r : LabelGraph.Row) (hr : r ∈ rows614) : r ∈ blockRows := by
  rw [src614] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src615 : rows615 = (r011520.drop 88).take 15 := by decide +kernel
theorem actual615 (r : LabelGraph.Row) (hr : r ∈ rows615) : r ∈ blockRows := by
  rw [src615] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src616 : rows616 = (r011520.drop 103).take 15 := by decide +kernel
theorem actual616 (r : LabelGraph.Row) (hr : r ∈ rows616) : r ∈ blockRows := by
  rw [src616] at hr
  exact chunk11520 (mem_slice rfl hr)

private theorem src617 : rows617 = (r011520.drop 118).take 10 ++ (r011648.drop 0).take 5 := by decide +kernel
theorem actual617 (r : LabelGraph.Row) (hr : r ∈ rows617) : r ∈ blockRows := by
  rw [src617] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk11520 (mem_slice rfl h)) (fun h => chunk11648 (mem_slice rfl h))

private theorem src618 : rows618 = (r011648.drop 5).take 15 := by decide +kernel
theorem actual618 (r : LabelGraph.Row) (hr : r ∈ rows618) : r ∈ blockRows := by
  rw [src618] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src619 : rows619 = (r011648.drop 20).take 11 := by decide +kernel
theorem actual619 (r : LabelGraph.Row) (hr : r ∈ rows619) : r ∈ blockRows := by
  rw [src619] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src620 : rows620 = (r011648.drop 31).take 15 := by decide +kernel
theorem actual620 (r : LabelGraph.Row) (hr : r ∈ rows620) : r ∈ blockRows := by
  rw [src620] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src621 : rows621 = (r011648.drop 46).take 15 := by decide +kernel
theorem actual621 (r : LabelGraph.Row) (hr : r ∈ rows621) : r ∈ blockRows := by
  rw [src621] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src622 : rows622 = (r011648.drop 61).take 15 := by decide +kernel
theorem actual622 (r : LabelGraph.Row) (hr : r ∈ rows622) : r ∈ blockRows := by
  rw [src622] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src623 : rows623 = (r011648.drop 76).take 15 := by decide +kernel
theorem actual623 (r : LabelGraph.Row) (hr : r ∈ rows623) : r ∈ blockRows := by
  rw [src623] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src624 : rows624 = (r011648.drop 91).take 17 := by decide +kernel
theorem actual624 (r : LabelGraph.Row) (hr : r ∈ rows624) : r ∈ blockRows := by
  rw [src624] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src625 : rows625 = (r011648.drop 108).take 11 := by decide +kernel
theorem actual625 (r : LabelGraph.Row) (hr : r ∈ rows625) : r ∈ blockRows := by
  rw [src625] at hr
  exact chunk11648 (mem_slice rfl hr)

private theorem src626 : rows626 = (r011648.drop 119).take 9 ++ (r011776.drop 0).take 3 := by decide +kernel
theorem actual626 (r : LabelGraph.Row) (hr : r ∈ rows626) : r ∈ blockRows := by
  rw [src626] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk11648 (mem_slice rfl h)) (fun h => chunk11776 (mem_slice rfl h))

private theorem src627 : rows627 = (r011776.drop 3).take 15 := by decide +kernel
theorem actual627 (r : LabelGraph.Row) (hr : r ∈ rows627) : r ∈ blockRows := by
  rw [src627] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src628 : rows628 = (r011776.drop 18).take 15 := by decide +kernel
theorem actual628 (r : LabelGraph.Row) (hr : r ∈ rows628) : r ∈ blockRows := by
  rw [src628] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src629 : rows629 = (r011776.drop 33).take 15 := by decide +kernel
theorem actual629 (r : LabelGraph.Row) (hr : r ∈ rows629) : r ∈ blockRows := by
  rw [src629] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src2872 : rows2872 = (r043904.drop 86).take 15 := by decide +kernel
theorem actual2872 (r : LabelGraph.Row) (hr : r ∈ rows2872) : r ∈ blockRows := by
  rw [src2872] at hr
  exact chunk43904 (mem_slice rfl hr)

private theorem src2873 : rows2873 = (r043904.drop 101).take 15 := by decide +kernel
theorem actual2873 (r : LabelGraph.Row) (hr : r ∈ rows2873) : r ∈ blockRows := by
  rw [src2873] at hr
  exact chunk43904 (mem_slice rfl hr)

private theorem src2874 : rows2874 = (r043904.drop 116).take 12 ++ (r044032.drop 0).take 3 := by decide +kernel
theorem actual2874 (r : LabelGraph.Row) (hr : r ∈ rows2874) : r ∈ blockRows := by
  rw [src2874] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43904 (mem_slice rfl h)) (fun h => chunk44032 (mem_slice rfl h))

private theorem src2875 : rows2875 = (r044032.drop 3).take 12 := by decide +kernel
theorem actual2875 (r : LabelGraph.Row) (hr : r ∈ rows2875) : r ∈ blockRows := by
  rw [src2875] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2876 : rows2876 = (r044032.drop 15).take 11 := by decide +kernel
theorem actual2876 (r : LabelGraph.Row) (hr : r ∈ rows2876) : r ∈ blockRows := by
  rw [src2876] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2877 : rows2877 = (r044032.drop 26).take 17 := by decide +kernel
theorem actual2877 (r : LabelGraph.Row) (hr : r ∈ rows2877) : r ∈ blockRows := by
  rw [src2877] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2878 : rows2878 = (r044032.drop 43).take 15 := by decide +kernel
theorem actual2878 (r : LabelGraph.Row) (hr : r ∈ rows2878) : r ∈ blockRows := by
  rw [src2878] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2879 : rows2879 = (r044032.drop 58).take 15 := by decide +kernel
theorem actual2879 (r : LabelGraph.Row) (hr : r ∈ rows2879) : r ∈ blockRows := by
  rw [src2879] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2880 : rows2880 = (r044032.drop 73).take 15 := by decide +kernel
theorem actual2880 (r : LabelGraph.Row) (hr : r ∈ rows2880) : r ∈ blockRows := by
  rw [src2880] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2881 : rows2881 = (r044032.drop 88).take 15 := by decide +kernel
theorem actual2881 (r : LabelGraph.Row) (hr : r ∈ rows2881) : r ∈ blockRows := by
  rw [src2881] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2882 : rows2882 = (r044032.drop 103).take 11 := by decide +kernel
theorem actual2882 (r : LabelGraph.Row) (hr : r ∈ rows2882) : r ∈ blockRows := by
  rw [src2882] at hr
  exact chunk44032 (mem_slice rfl hr)

private theorem src2883 : rows2883 = (r044032.drop 114).take 14 ++ (r044160.drop 0).take 1 := by decide +kernel
theorem actual2883 (r : LabelGraph.Row) (hr : r ∈ rows2883) : r ∈ blockRows := by
  rw [src2883] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk44032 (mem_slice rfl h)) (fun h => chunk44160 (mem_slice rfl h))

private theorem src2884 : rows2884 = (r044160.drop 1).take 15 := by decide +kernel
theorem actual2884 (r : LabelGraph.Row) (hr : r ∈ rows2884) : r ∈ blockRows := by
  rw [src2884] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2885 : rows2885 = (r044160.drop 16).take 15 := by decide +kernel
theorem actual2885 (r : LabelGraph.Row) (hr : r ∈ rows2885) : r ∈ blockRows := by
  rw [src2885] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2886 : rows2886 = (r044160.drop 31).take 15 := by decide +kernel
theorem actual2886 (r : LabelGraph.Row) (hr : r ∈ rows2886) : r ∈ blockRows := by
  rw [src2886] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2887 : rows2887 = (r044160.drop 46).take 12 := by decide +kernel
theorem actual2887 (r : LabelGraph.Row) (hr : r ∈ rows2887) : r ∈ blockRows := by
  rw [src2887] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2888 : rows2888 = (r044160.drop 58).take 17 := by decide +kernel
theorem actual2888 (r : LabelGraph.Row) (hr : r ∈ rows2888) : r ∈ blockRows := by
  rw [src2888] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2889 : rows2889 = (r044160.drop 75).take 7 := by decide +kernel
theorem actual2889 (r : LabelGraph.Row) (hr : r ∈ rows2889) : r ∈ blockRows := by
  rw [src2889] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2890 : rows2890 = (r044160.drop 82).take 15 := by decide +kernel
theorem actual2890 (r : LabelGraph.Row) (hr : r ∈ rows2890) : r ∈ blockRows := by
  rw [src2890] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2891 : rows2891 = (r044160.drop 97).take 11 := by decide +kernel
theorem actual2891 (r : LabelGraph.Row) (hr : r ∈ rows2891) : r ∈ blockRows := by
  rw [src2891] at hr
  exact chunk44160 (mem_slice rfl hr)

private theorem src2892 : rows2892 = (r044160.drop 108).take 12 := by decide +kernel
theorem actual2892 (r : LabelGraph.Row) (hr : r ∈ rows2892) : r ∈ blockRows := by
  rw [src2892] at hr
  exact chunk44160 (mem_slice rfl hr)

theorem refl609 : ∀ r ∈ rows609, ∃ q ∈ rows2892, MirrorRow r q :=
  reflectRow_reached rows609 rows2892 (by decide +kernel)

theorem refl610 : ∀ r ∈ rows610, ∃ q ∈ rows2891, MirrorRow r q :=
  reflectRow_reached rows610 rows2891 (by decide +kernel)

theorem refl611 : ∀ r ∈ rows611, ∃ q ∈ rows2890, MirrorRow r q :=
  reflectRow_reached rows611 rows2890 (by decide +kernel)

theorem refl612 : ∀ r ∈ rows612, ∃ q ∈ rows2889, MirrorRow r q :=
  reflectRow_reached rows612 rows2889 (by decide +kernel)

theorem refl613 : ∀ r ∈ rows613, ∃ q ∈ rows2888, MirrorRow r q :=
  reflectRow_reached rows613 rows2888 (by decide +kernel)

theorem refl614 : ∀ r ∈ rows614, ∃ q ∈ rows2887, MirrorRow r q :=
  reflectRow_reached rows614 rows2887 (by decide +kernel)

theorem refl615 : ∀ r ∈ rows615, ∃ q ∈ rows2886, MirrorRow r q :=
  reflectRow_reached rows615 rows2886 (by decide +kernel)

theorem refl616 : ∀ r ∈ rows616, ∃ q ∈ rows2885, MirrorRow r q :=
  reflectRow_reached rows616 rows2885 (by decide +kernel)

theorem refl617 : ∀ r ∈ rows617, ∃ q ∈ rows2884, MirrorRow r q :=
  reflectRow_reached rows617 rows2884 (by decide +kernel)

theorem refl618 : ∀ r ∈ rows618, ∃ q ∈ rows2883, MirrorRow r q :=
  reflectRow_reached rows618 rows2883 (by decide +kernel)

theorem refl619 : ∀ r ∈ rows619, ∃ q ∈ rows2882, MirrorRow r q :=
  reflectRow_reached rows619 rows2882 (by decide +kernel)

theorem refl620 : ∀ r ∈ rows620, ∃ q ∈ rows2881, MirrorRow r q :=
  reflectRow_reached rows620 rows2881 (by decide +kernel)

theorem refl621 : ∀ r ∈ rows621, ∃ q ∈ rows2880, MirrorRow r q :=
  reflectRow_reached rows621 rows2880 (by decide +kernel)

theorem refl622 : ∀ r ∈ rows622, ∃ q ∈ rows2879, MirrorRow r q :=
  reflectRow_reached rows622 rows2879 (by decide +kernel)

theorem refl623 : ∀ r ∈ rows623, ∃ q ∈ rows2878, MirrorRow r q :=
  reflectRow_reached rows623 rows2878 (by decide +kernel)

theorem refl624 : ∀ r ∈ rows624, ∃ q ∈ rows2877, MirrorRow r q :=
  reflectRow_reached rows624 rows2877 (by decide +kernel)

theorem refl625 : ∀ r ∈ rows625, ∃ q ∈ rows2876, MirrorRow r q :=
  reflectRow_reached rows625 rows2876 (by decide +kernel)

theorem refl626 : ∀ r ∈ rows626, ∃ q ∈ rows2875, MirrorRow r q :=
  reflectRow_reached rows626 rows2875 (by decide +kernel)

theorem refl627 : ∀ r ∈ rows627, ∃ q ∈ rows2874, MirrorRow r q :=
  reflectRow_reached rows627 rows2874 (by decide +kernel)

theorem refl628 : ∀ r ∈ rows628, ∃ q ∈ rows2873, MirrorRow r q :=
  reflectRow_reached rows628 rows2873 (by decide +kernel)

theorem refl629 : ∀ r ∈ rows629, ∃ q ∈ rows2872, MirrorRow r q :=
  reflectRow_reached rows629 rows2872 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair609 : RangePair 609 610 :=
  onePair 609 (pair_covered ret_all_complete scope ranks609 linked (by decide +kernel) 609 22 (by decide)
    rows609 rows2892 actual609 actual2892 refl609 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check609))

private theorem pair610 : RangePair 610 611 :=
  onePair 610 (pair_covered ret_all_complete scope ranks610 linked (by decide +kernel) 610 22 (by decide)
    rows610 rows2891 actual610 actual2891 refl610 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check610))

private theorem pair611 : RangePair 611 612 :=
  onePair 611 (pair_covered ret_all_complete scope ranks611 linked (by decide +kernel) 611 22 (by decide)
    rows611 rows2890 actual611 actual2890 refl611 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check611))

private theorem pair612 : RangePair 612 613 :=
  onePair 612 (pair_covered ret_all_complete scope ranks612 linked (by decide +kernel) 612 22 (by decide)
    rows612 rows2889 actual612 actual2889 refl612 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check612))

private theorem pair613 : RangePair 613 614 :=
  onePair 613 (pair_covered ret_all_complete scope ranks613 linked (by decide +kernel) 613 22 (by decide)
    rows613 rows2888 actual613 actual2888 refl613 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check613))

private theorem pair614 : RangePair 614 615 :=
  onePair 614 (pair_covered ret_all_complete scope ranks614 linked (by decide +kernel) 614 22 (by decide)
    rows614 rows2887 actual614 actual2887 refl614 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check614))

private theorem pair615 : RangePair 615 616 :=
  onePair 615 (pair_covered ret_all_complete scope ranks615 linked (by decide +kernel) 615 22 (by decide)
    rows615 rows2886 actual615 actual2886 refl615 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check615))

private theorem pair616 : RangePair 616 617 :=
  onePair 616 (pair_covered ret_all_complete scope ranks616 linked (by decide +kernel) 616 22 (by decide)
    rows616 rows2885 actual616 actual2885 refl616 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check616))

private theorem pair617 : RangePair 617 618 :=
  onePair 617 (pair_covered ret_all_complete scope ranks617 linked (by decide +kernel) 617 22 (by decide)
    rows617 rows2884 actual617 actual2884 refl617 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check617))

private theorem pair618 : RangePair 618 619 :=
  onePair 618 (pair_covered ret_all_complete scope ranks618 linked (by decide +kernel) 618 22 (by decide)
    rows618 rows2883 actual618 actual2883 refl618 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check618))

private theorem pair619 : RangePair 619 620 :=
  onePair 619 (pair_covered ret_all_complete scope ranks619 linked (by decide +kernel) 619 22 (by decide)
    rows619 rows2882 actual619 actual2882 refl619 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check619))

private theorem pair620 : RangePair 620 621 :=
  onePair 620 (pair_covered ret_all_complete scope ranks620 linked (by decide +kernel) 620 22 (by decide)
    rows620 rows2881 actual620 actual2881 refl620 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check620))

private theorem pair621 : RangePair 621 622 :=
  onePair 621 (pair_covered ret_all_complete scope ranks621 linked (by decide +kernel) 621 22 (by decide)
    rows621 rows2880 actual621 actual2880 refl621 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check621))

private theorem pair622 : RangePair 622 623 :=
  onePair 622 (pair_covered ret_all_complete scope ranks622 linked (by decide +kernel) 622 22 (by decide)
    rows622 rows2879 actual622 actual2879 refl622 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check622))

private theorem pair623 : RangePair 623 624 :=
  onePair 623 (pair_covered ret_all_complete scope ranks623 linked (by decide +kernel) 623 22 (by decide)
    rows623 rows2878 actual623 actual2878 refl623 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check623))

private theorem pair624 : RangePair 624 625 :=
  onePair 624 (pair_covered ret_all_complete scope ranks624 linked (by decide +kernel) 624 22 (by decide)
    rows624 rows2877 actual624 actual2877 refl624 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check624))

private theorem pair625 : RangePair 625 626 :=
  onePair 625 (pair_covered ret_all_complete scope ranks625 linked (by decide +kernel) 625 22 (by decide)
    rows625 rows2876 actual625 actual2876 refl625 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check625))

private theorem pair626 : RangePair 626 627 :=
  onePair 626 (pair_covered ret_all_complete scope ranks626 linked (by decide +kernel) 626 22 (by decide)
    rows626 rows2875 actual626 actual2875 refl626 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check626))

private theorem pair627 : RangePair 627 628 :=
  onePair 627 (pair_covered ret_all_complete scope ranks627 linked (by decide +kernel) 627 22 (by decide)
    rows627 rows2874 actual627 actual2874 refl627 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check627))

private theorem pair628 : RangePair 628 629 :=
  onePair 628 (pair_covered ret_all_complete scope ranks628 linked (by decide +kernel) 628 22 (by decide)
    rows628 rows2873 actual628 actual2873 refl628 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check628))

private theorem pair629 : RangePair 629 630 :=
  onePair 629 (pair_covered ret_all_complete scope ranks629 linked (by decide +kernel) 629 22 (by decide)
    rows629 rows2872 actual629 actual2872 refl629 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check629))

theorem complete : RangePair 609 630 := 
  (joinPair (joinPair (joinPair (joinPair pair609 pair610) (joinPair pair611 (joinPair pair612 pair613))) (joinPair (joinPair pair614 pair615) (joinPair pair616 (joinPair pair617 pair618)))) (joinPair (joinPair (joinPair pair619 pair620) (joinPair pair621 (joinPair pair622 pair623))) (joinPair (joinPair pair624 (joinPair pair625 pair626)) (joinPair pair627 (joinPair pair628 pair629)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0609_0630
