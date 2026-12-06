import Zimin.F42.BlockCatalogue.UpperBlocks.B0630_0649.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0630_0649
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk11776 {r : LabelGraph.Row} (h : r ∈ r011776) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk11904 {r : LabelGraph.Row} (h : r ∈ r011904) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk12032 {r : LabelGraph.Row} (h : r ∈ r012032) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk43648 {r : LabelGraph.Row} (h : r ∈ r043648) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43776 {r : LabelGraph.Row} (h : r ∈ r043776) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem chunk43904 {r : LabelGraph.Row} (h : r ∈ r043904) : r ∈ blockRows := by
  have hs : r ∈ seg040960 := by
    simp only [seg040960, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inr (hs))))

private theorem src630 : rows630 = (r011776.drop 48).take 15 := by decide +kernel
theorem actual630 (r : LabelGraph.Row) (hr : r ∈ rows630) : r ∈ blockRows := by
  rw [src630] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src631 : rows631 = (r011776.drop 63).take 15 := by decide +kernel
theorem actual631 (r : LabelGraph.Row) (hr : r ∈ rows631) : r ∈ blockRows := by
  rw [src631] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src632 : rows632 = (r011776.drop 78).take 15 := by decide +kernel
theorem actual632 (r : LabelGraph.Row) (hr : r ∈ rows632) : r ∈ blockRows := by
  rw [src632] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src633 : rows633 = (r011776.drop 93).take 15 := by decide +kernel
theorem actual633 (r : LabelGraph.Row) (hr : r ∈ rows633) : r ∈ blockRows := by
  rw [src633] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src634 : rows634 = (r011776.drop 108).take 15 := by decide +kernel
theorem actual634 (r : LabelGraph.Row) (hr : r ∈ rows634) : r ∈ blockRows := by
  rw [src634] at hr
  exact chunk11776 (mem_slice rfl hr)

private theorem src635 : rows635 = (r011776.drop 123).take 5 ++ (r011904.drop 0).take 10 := by decide +kernel
theorem actual635 (r : LabelGraph.Row) (hr : r ∈ rows635) : r ∈ blockRows := by
  rw [src635] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk11776 (mem_slice rfl h)) (fun h => chunk11904 (mem_slice rfl h))

private theorem src636 : rows636 = (r011904.drop 10).take 11 := by decide +kernel
theorem actual636 (r : LabelGraph.Row) (hr : r ∈ rows636) : r ∈ blockRows := by
  rw [src636] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src637 : rows637 = (r011904.drop 21).take 15 := by decide +kernel
theorem actual637 (r : LabelGraph.Row) (hr : r ∈ rows637) : r ∈ blockRows := by
  rw [src637] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src638 : rows638 = (r011904.drop 36).take 18 := by decide +kernel
theorem actual638 (r : LabelGraph.Row) (hr : r ∈ rows638) : r ∈ blockRows := by
  rw [src638] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src639 : rows639 = (r011904.drop 54).take 12 := by decide +kernel
theorem actual639 (r : LabelGraph.Row) (hr : r ∈ rows639) : r ∈ blockRows := by
  rw [src639] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src640 : rows640 = (r011904.drop 66).take 15 := by decide +kernel
theorem actual640 (r : LabelGraph.Row) (hr : r ∈ rows640) : r ∈ blockRows := by
  rw [src640] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src641 : rows641 = (r011904.drop 81).take 18 := by decide +kernel
theorem actual641 (r : LabelGraph.Row) (hr : r ∈ rows641) : r ∈ blockRows := by
  rw [src641] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src642 : rows642 = (r011904.drop 99).take 12 := by decide +kernel
theorem actual642 (r : LabelGraph.Row) (hr : r ∈ rows642) : r ∈ blockRows := by
  rw [src642] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src643 : rows643 = (r011904.drop 111).take 11 := by decide +kernel
theorem actual643 (r : LabelGraph.Row) (hr : r ∈ rows643) : r ∈ blockRows := by
  rw [src643] at hr
  exact chunk11904 (mem_slice rfl hr)

private theorem src644 : rows644 = (r011904.drop 122).take 6 ++ (r012032.drop 0).take 9 := by decide +kernel
theorem actual644 (r : LabelGraph.Row) (hr : r ∈ rows644) : r ∈ blockRows := by
  rw [src644] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk11904 (mem_slice rfl h)) (fun h => chunk12032 (mem_slice rfl h))

private theorem src645 : rows645 = (r012032.drop 9).take 15 := by decide +kernel
theorem actual645 (r : LabelGraph.Row) (hr : r ∈ rows645) : r ∈ blockRows := by
  rw [src645] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src646 : rows646 = (r012032.drop 24).take 11 := by decide +kernel
theorem actual646 (r : LabelGraph.Row) (hr : r ∈ rows646) : r ∈ blockRows := by
  rw [src646] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src647 : rows647 = (r012032.drop 35).take 15 := by decide +kernel
theorem actual647 (r : LabelGraph.Row) (hr : r ∈ rows647) : r ∈ blockRows := by
  rw [src647] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src648 : rows648 = (r012032.drop 50).take 18 := by decide +kernel
theorem actual648 (r : LabelGraph.Row) (hr : r ∈ rows648) : r ∈ blockRows := by
  rw [src648] at hr
  exact chunk12032 (mem_slice rfl hr)

private theorem src2853 : rows2853 = (r043648.drop 66).take 18 := by decide +kernel
theorem actual2853 (r : LabelGraph.Row) (hr : r ∈ rows2853) : r ∈ blockRows := by
  rw [src2853] at hr
  exact chunk43648 (mem_slice rfl hr)

private theorem src2854 : rows2854 = (r043648.drop 84).take 15 := by decide +kernel
theorem actual2854 (r : LabelGraph.Row) (hr : r ∈ rows2854) : r ∈ blockRows := by
  rw [src2854] at hr
  exact chunk43648 (mem_slice rfl hr)

private theorem src2855 : rows2855 = (r043648.drop 99).take 11 := by decide +kernel
theorem actual2855 (r : LabelGraph.Row) (hr : r ∈ rows2855) : r ∈ blockRows := by
  rw [src2855] at hr
  exact chunk43648 (mem_slice rfl hr)

private theorem src2856 : rows2856 = (r043648.drop 110).take 15 := by decide +kernel
theorem actual2856 (r : LabelGraph.Row) (hr : r ∈ rows2856) : r ∈ blockRows := by
  rw [src2856] at hr
  exact chunk43648 (mem_slice rfl hr)

private theorem src2857 : rows2857 = (r043648.drop 125).take 3 ++ (r043776.drop 0).take 12 := by decide +kernel
theorem actual2857 (r : LabelGraph.Row) (hr : r ∈ rows2857) : r ∈ blockRows := by
  rw [src2857] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43648 (mem_slice rfl h)) (fun h => chunk43776 (mem_slice rfl h))

private theorem src2858 : rows2858 = (r043776.drop 12).take 11 := by decide +kernel
theorem actual2858 (r : LabelGraph.Row) (hr : r ∈ rows2858) : r ∈ blockRows := by
  rw [src2858] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2859 : rows2859 = (r043776.drop 23).take 12 := by decide +kernel
theorem actual2859 (r : LabelGraph.Row) (hr : r ∈ rows2859) : r ∈ blockRows := by
  rw [src2859] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2860 : rows2860 = (r043776.drop 35).take 18 := by decide +kernel
theorem actual2860 (r : LabelGraph.Row) (hr : r ∈ rows2860) : r ∈ blockRows := by
  rw [src2860] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2861 : rows2861 = (r043776.drop 53).take 15 := by decide +kernel
theorem actual2861 (r : LabelGraph.Row) (hr : r ∈ rows2861) : r ∈ blockRows := by
  rw [src2861] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2862 : rows2862 = (r043776.drop 68).take 12 := by decide +kernel
theorem actual2862 (r : LabelGraph.Row) (hr : r ∈ rows2862) : r ∈ blockRows := by
  rw [src2862] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2863 : rows2863 = (r043776.drop 80).take 18 := by decide +kernel
theorem actual2863 (r : LabelGraph.Row) (hr : r ∈ rows2863) : r ∈ blockRows := by
  rw [src2863] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2864 : rows2864 = (r043776.drop 98).take 15 := by decide +kernel
theorem actual2864 (r : LabelGraph.Row) (hr : r ∈ rows2864) : r ∈ blockRows := by
  rw [src2864] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2865 : rows2865 = (r043776.drop 113).take 11 := by decide +kernel
theorem actual2865 (r : LabelGraph.Row) (hr : r ∈ rows2865) : r ∈ blockRows := by
  rw [src2865] at hr
  exact chunk43776 (mem_slice rfl hr)

private theorem src2866 : rows2866 = (r043776.drop 124).take 4 ++ (r043904.drop 0).take 11 := by decide +kernel
theorem actual2866 (r : LabelGraph.Row) (hr : r ∈ rows2866) : r ∈ blockRows := by
  rw [src2866] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk43776 (mem_slice rfl h)) (fun h => chunk43904 (mem_slice rfl h))

private theorem src2867 : rows2867 = (r043904.drop 11).take 15 := by decide +kernel
theorem actual2867 (r : LabelGraph.Row) (hr : r ∈ rows2867) : r ∈ blockRows := by
  rw [src2867] at hr
  exact chunk43904 (mem_slice rfl hr)

private theorem src2868 : rows2868 = (r043904.drop 26).take 15 := by decide +kernel
theorem actual2868 (r : LabelGraph.Row) (hr : r ∈ rows2868) : r ∈ blockRows := by
  rw [src2868] at hr
  exact chunk43904 (mem_slice rfl hr)

private theorem src2869 : rows2869 = (r043904.drop 41).take 15 := by decide +kernel
theorem actual2869 (r : LabelGraph.Row) (hr : r ∈ rows2869) : r ∈ blockRows := by
  rw [src2869] at hr
  exact chunk43904 (mem_slice rfl hr)

private theorem src2870 : rows2870 = (r043904.drop 56).take 15 := by decide +kernel
theorem actual2870 (r : LabelGraph.Row) (hr : r ∈ rows2870) : r ∈ blockRows := by
  rw [src2870] at hr
  exact chunk43904 (mem_slice rfl hr)

private theorem src2871 : rows2871 = (r043904.drop 71).take 15 := by decide +kernel
theorem actual2871 (r : LabelGraph.Row) (hr : r ∈ rows2871) : r ∈ blockRows := by
  rw [src2871] at hr
  exact chunk43904 (mem_slice rfl hr)

theorem refl630 : ∀ r ∈ rows630, ∃ q ∈ rows2871, MirrorRow r q :=
  reflectRow_reached rows630 rows2871 (by decide +kernel)

theorem refl631 : ∀ r ∈ rows631, ∃ q ∈ rows2870, MirrorRow r q :=
  reflectRow_reached rows631 rows2870 (by decide +kernel)

theorem refl632 : ∀ r ∈ rows632, ∃ q ∈ rows2869, MirrorRow r q :=
  reflectRow_reached rows632 rows2869 (by decide +kernel)

theorem refl633 : ∀ r ∈ rows633, ∃ q ∈ rows2868, MirrorRow r q :=
  reflectRow_reached rows633 rows2868 (by decide +kernel)

theorem refl634 : ∀ r ∈ rows634, ∃ q ∈ rows2867, MirrorRow r q :=
  reflectRow_reached rows634 rows2867 (by decide +kernel)

theorem refl635 : ∀ r ∈ rows635, ∃ q ∈ rows2866, MirrorRow r q :=
  reflectRow_reached rows635 rows2866 (by decide +kernel)

theorem refl636 : ∀ r ∈ rows636, ∃ q ∈ rows2865, MirrorRow r q :=
  reflectRow_reached rows636 rows2865 (by decide +kernel)

theorem refl637 : ∀ r ∈ rows637, ∃ q ∈ rows2864, MirrorRow r q :=
  reflectRow_reached rows637 rows2864 (by decide +kernel)

theorem refl638 : ∀ r ∈ rows638, ∃ q ∈ rows2863, MirrorRow r q :=
  reflectRow_reached rows638 rows2863 (by decide +kernel)

theorem refl639 : ∀ r ∈ rows639, ∃ q ∈ rows2862, MirrorRow r q :=
  reflectRow_reached rows639 rows2862 (by decide +kernel)

theorem refl640 : ∀ r ∈ rows640, ∃ q ∈ rows2861, MirrorRow r q :=
  reflectRow_reached rows640 rows2861 (by decide +kernel)

theorem refl641 : ∀ r ∈ rows641, ∃ q ∈ rows2860, MirrorRow r q :=
  reflectRow_reached rows641 rows2860 (by decide +kernel)

theorem refl642 : ∀ r ∈ rows642, ∃ q ∈ rows2859, MirrorRow r q :=
  reflectRow_reached rows642 rows2859 (by decide +kernel)

theorem refl643 : ∀ r ∈ rows643, ∃ q ∈ rows2858, MirrorRow r q :=
  reflectRow_reached rows643 rows2858 (by decide +kernel)

theorem refl644 : ∀ r ∈ rows644, ∃ q ∈ rows2857, MirrorRow r q :=
  reflectRow_reached rows644 rows2857 (by decide +kernel)

theorem refl645 : ∀ r ∈ rows645, ∃ q ∈ rows2856, MirrorRow r q :=
  reflectRow_reached rows645 rows2856 (by decide +kernel)

theorem refl646 : ∀ r ∈ rows646, ∃ q ∈ rows2855, MirrorRow r q :=
  reflectRow_reached rows646 rows2855 (by decide +kernel)

theorem refl647 : ∀ r ∈ rows647, ∃ q ∈ rows2854, MirrorRow r q :=
  reflectRow_reached rows647 rows2854 (by decide +kernel)

theorem refl648 : ∀ r ∈ rows648, ∃ q ∈ rows2853, MirrorRow r q :=
  reflectRow_reached rows648 rows2853 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair630 : RangePair 630 631 :=
  onePair 630 (pair_covered ret_all_complete scope ranks630 linked (by decide +kernel) 630 22 (by decide)
    rows630 rows2871 actual630 actual2871 refl630 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check630))

private theorem pair631 : RangePair 631 632 :=
  onePair 631 (pair_covered ret_all_complete scope ranks631 linked (by decide +kernel) 631 22 (by decide)
    rows631 rows2870 actual631 actual2870 refl631 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check631))

private theorem pair632 : RangePair 632 633 :=
  onePair 632 (pair_covered ret_all_complete scope ranks632 linked (by decide +kernel) 632 22 (by decide)
    rows632 rows2869 actual632 actual2869 refl632 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check632))

private theorem pair633 : RangePair 633 634 :=
  onePair 633 (pair_covered ret_all_complete scope ranks633 linked (by decide +kernel) 633 22 (by decide)
    rows633 rows2868 actual633 actual2868 refl633 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check633))

private theorem pair634 : RangePair 634 635 :=
  onePair 634 (pair_covered ret_all_complete scope ranks634 linked (by decide +kernel) 634 22 (by decide)
    rows634 rows2867 actual634 actual2867 refl634 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check634))

private theorem pair635 : RangePair 635 636 :=
  onePair 635 (pair_covered ret_all_complete scope ranks635 linked (by decide +kernel) 635 22 (by decide)
    rows635 rows2866 actual635 actual2866 refl635 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check635))

private theorem pair636 : RangePair 636 637 :=
  onePair 636 (pair_covered ret_all_complete scope ranks636 linked (by decide +kernel) 636 22 (by decide)
    rows636 rows2865 actual636 actual2865 refl636 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check636))

private theorem pair637 : RangePair 637 638 :=
  onePair 637 (pair_covered ret_all_complete scope ranks637 linked (by decide +kernel) 637 22 (by decide)
    rows637 rows2864 actual637 actual2864 refl637 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check637))

private theorem pair638 : RangePair 638 639 :=
  onePair 638 (pair_covered ret_all_complete scope ranks638 linked (by decide +kernel) 638 22 (by decide)
    rows638 rows2863 actual638 actual2863 refl638 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check638))

private theorem pair639 : RangePair 639 640 :=
  onePair 639 (pair_covered ret_all_complete scope ranks639 linked (by decide +kernel) 639 22 (by decide)
    rows639 rows2862 actual639 actual2862 refl639 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check639))

private theorem pair640 : RangePair 640 641 :=
  onePair 640 (pair_covered ret_all_complete scope ranks640 linked (by decide +kernel) 640 22 (by decide)
    rows640 rows2861 actual640 actual2861 refl640 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check640))

private theorem pair641 : RangePair 641 642 :=
  onePair 641 (pair_covered ret_all_complete scope ranks641 linked (by decide +kernel) 641 22 (by decide)
    rows641 rows2860 actual641 actual2860 refl641 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check641))

private theorem pair642 : RangePair 642 643 :=
  onePair 642 (pair_covered ret_all_complete scope ranks642 linked (by decide +kernel) 642 22 (by decide)
    rows642 rows2859 actual642 actual2859 refl642 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check642))

private theorem pair643 : RangePair 643 644 :=
  onePair 643 (pair_covered ret_all_complete scope ranks643 linked (by decide +kernel) 643 22 (by decide)
    rows643 rows2858 actual643 actual2858 refl643 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check643))

private theorem pair644 : RangePair 644 645 :=
  onePair 644 (pair_covered ret_all_complete scope ranks644 linked (by decide +kernel) 644 22 (by decide)
    rows644 rows2857 actual644 actual2857 refl644 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check644))

private theorem pair645 : RangePair 645 646 :=
  onePair 645 (pair_covered ret_all_complete scope ranks645 linked (by decide +kernel) 645 22 (by decide)
    rows645 rows2856 actual645 actual2856 refl645 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check645))

private theorem pair646 : RangePair 646 647 :=
  onePair 646 (pair_covered ret_all_complete scope ranks646 linked (by decide +kernel) 646 22 (by decide)
    rows646 rows2855 actual646 actual2855 refl646 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check646))

private theorem pair647 : RangePair 647 648 :=
  onePair 647 (pair_covered ret_all_complete scope ranks647 linked (by decide +kernel) 647 22 (by decide)
    rows647 rows2854 actual647 actual2854 refl647 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check647))

private theorem pair648 : RangePair 648 649 :=
  onePair 648 (pair_covered ret_all_complete scope ranks648 linked (by decide +kernel) 648 22 (by decide)
    rows648 rows2853 actual648 actual2853 refl648 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check648))

theorem complete : RangePair 630 649 := 
  (joinPair (joinPair (joinPair (joinPair pair630 pair631) (joinPair pair632 pair633)) (joinPair (joinPair pair634 pair635) (joinPair pair636 (joinPair pair637 pair638)))) (joinPair (joinPair (joinPair pair639 pair640) (joinPair pair641 (joinPair pair642 pair643))) (joinPair (joinPair pair644 pair645) (joinPair pair646 (joinPair pair647 pair648)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0630_0649
