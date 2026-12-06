import Zimin.F42.BlockCatalogue.UpperBlocks.B0000_0016.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0000_0016
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk0 {r : LabelGraph.Row} (h : r ∈ r000000) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk128 {r : LabelGraph.Row} (h : r ∈ r000128) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk256 {r : LabelGraph.Row} (h : r ∈ r000256) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk55424 {r : LabelGraph.Row} (h : r ∈ r055424) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk55552 {r : LabelGraph.Row} (h : r ∈ r055552) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk55680 {r : LabelGraph.Row} (h : r ∈ r055680) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk55808 {r : LabelGraph.Row} (h : r ∈ r055808) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src0 : rows0 = (r000000.drop 0).take 1 := by decide +kernel
theorem actual0 (r : LabelGraph.Row) (hr : r ∈ rows0) : r ∈ blockRows := by
  rw [src0] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src1 : rows1 = (r000000.drop 1).take 9 := by decide +kernel
theorem actual1 (r : LabelGraph.Row) (hr : r ∈ rows1) : r ∈ blockRows := by
  rw [src1] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src2 : rows2 = (r000000.drop 10).take 9 := by decide +kernel
theorem actual2 (r : LabelGraph.Row) (hr : r ∈ rows2) : r ∈ blockRows := by
  rw [src2] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src3 : rows3 = (r000000.drop 19).take 17 := by decide +kernel
theorem actual3 (r : LabelGraph.Row) (hr : r ∈ rows3) : r ∈ blockRows := by
  rw [src3] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src4 : rows4 = (r000000.drop 36).take 17 := by decide +kernel
theorem actual4 (r : LabelGraph.Row) (hr : r ∈ rows4) : r ∈ blockRows := by
  rw [src4] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src5 : rows5 = (r000000.drop 53).take 25 := by decide +kernel
theorem actual5 (r : LabelGraph.Row) (hr : r ∈ rows5) : r ∈ blockRows := by
  rw [src5] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src6 : rows6 = (r000000.drop 78).take 25 := by decide +kernel
theorem actual6 (r : LabelGraph.Row) (hr : r ∈ rows6) : r ∈ blockRows := by
  rw [src6] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src7 : rows7 = (r000000.drop 103).take 25 := by decide +kernel
theorem actual7 (r : LabelGraph.Row) (hr : r ∈ rows7) : r ∈ blockRows := by
  rw [src7] at hr
  exact chunk0 (mem_slice rfl hr)

private theorem src8 : rows8 = (r000128.drop 0).take 25 := by decide +kernel
theorem actual8 (r : LabelGraph.Row) (hr : r ∈ rows8) : r ∈ blockRows := by
  rw [src8] at hr
  exact chunk128 (mem_slice rfl hr)

private theorem src9 : rows9 = (r000128.drop 25).take 25 := by decide +kernel
theorem actual9 (r : LabelGraph.Row) (hr : r ∈ rows9) : r ∈ blockRows := by
  rw [src9] at hr
  exact chunk128 (mem_slice rfl hr)

private theorem src10 : rows10 = (r000128.drop 50).take 25 := by decide +kernel
theorem actual10 (r : LabelGraph.Row) (hr : r ∈ rows10) : r ∈ blockRows := by
  rw [src10] at hr
  exact chunk128 (mem_slice rfl hr)

private theorem src11 : rows11 = (r000128.drop 75).take 25 := by decide +kernel
theorem actual11 (r : LabelGraph.Row) (hr : r ∈ rows11) : r ∈ blockRows := by
  rw [src11] at hr
  exact chunk128 (mem_slice rfl hr)

private theorem src12 : rows12 = (r000128.drop 100).take 25 := by decide +kernel
theorem actual12 (r : LabelGraph.Row) (hr : r ∈ rows12) : r ∈ blockRows := by
  rw [src12] at hr
  exact chunk128 (mem_slice rfl hr)

private theorem src13 : rows13 = (r000128.drop 125).take 3 ++ (r000256.drop 0).take 14 := by decide +kernel
theorem actual13 (r : LabelGraph.Row) (hr : r ∈ rows13) : r ∈ blockRows := by
  rw [src13] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk128 (mem_slice rfl h)) (fun h => chunk256 (mem_slice rfl h))

private theorem src14 : rows14 = (r000256.drop 14).take 25 := by decide +kernel
theorem actual14 (r : LabelGraph.Row) (hr : r ∈ rows14) : r ∈ blockRows := by
  rw [src14] at hr
  exact chunk256 (mem_slice rfl hr)

private theorem src15 : rows15 = (r000256.drop 39).take 25 := by decide +kernel
theorem actual15 (r : LabelGraph.Row) (hr : r ∈ rows15) : r ∈ blockRows := by
  rw [src15] at hr
  exact chunk256 (mem_slice rfl hr)

private theorem src3486 : rows3486 = (r055424.drop 70).take 25 := by decide +kernel
theorem actual3486 (r : LabelGraph.Row) (hr : r ∈ rows3486) : r ∈ blockRows := by
  rw [src3486] at hr
  exact chunk55424 (mem_slice rfl hr)

private theorem src3487 : rows3487 = (r055424.drop 95).take 25 := by decide +kernel
theorem actual3487 (r : LabelGraph.Row) (hr : r ∈ rows3487) : r ∈ blockRows := by
  rw [src3487] at hr
  exact chunk55424 (mem_slice rfl hr)

private theorem src3488 : rows3488 = (r055424.drop 120).take 8 ++ (r055552.drop 0).take 9 := by decide +kernel
theorem actual3488 (r : LabelGraph.Row) (hr : r ∈ rows3488) : r ∈ blockRows := by
  rw [src3488] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk55424 (mem_slice rfl h)) (fun h => chunk55552 (mem_slice rfl h))

private theorem src3489 : rows3489 = (r055552.drop 9).take 25 := by decide +kernel
theorem actual3489 (r : LabelGraph.Row) (hr : r ∈ rows3489) : r ∈ blockRows := by
  rw [src3489] at hr
  exact chunk55552 (mem_slice rfl hr)

private theorem src3490 : rows3490 = (r055552.drop 34).take 25 := by decide +kernel
theorem actual3490 (r : LabelGraph.Row) (hr : r ∈ rows3490) : r ∈ blockRows := by
  rw [src3490] at hr
  exact chunk55552 (mem_slice rfl hr)

private theorem src3491 : rows3491 = (r055552.drop 59).take 25 := by decide +kernel
theorem actual3491 (r : LabelGraph.Row) (hr : r ∈ rows3491) : r ∈ blockRows := by
  rw [src3491] at hr
  exact chunk55552 (mem_slice rfl hr)

private theorem src3492 : rows3492 = (r055552.drop 84).take 25 := by decide +kernel
theorem actual3492 (r : LabelGraph.Row) (hr : r ∈ rows3492) : r ∈ blockRows := by
  rw [src3492] at hr
  exact chunk55552 (mem_slice rfl hr)

private theorem src3493 : rows3493 = (r055552.drop 109).take 19 ++ (r055680.drop 0).take 6 := by decide +kernel
theorem actual3493 (r : LabelGraph.Row) (hr : r ∈ rows3493) : r ∈ blockRows := by
  rw [src3493] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk55552 (mem_slice rfl h)) (fun h => chunk55680 (mem_slice rfl h))

private theorem src3494 : rows3494 = (r055680.drop 6).take 25 := by decide +kernel
theorem actual3494 (r : LabelGraph.Row) (hr : r ∈ rows3494) : r ∈ blockRows := by
  rw [src3494] at hr
  exact chunk55680 (mem_slice rfl hr)

private theorem src3495 : rows3495 = (r055680.drop 31).take 25 := by decide +kernel
theorem actual3495 (r : LabelGraph.Row) (hr : r ∈ rows3495) : r ∈ blockRows := by
  rw [src3495] at hr
  exact chunk55680 (mem_slice rfl hr)

private theorem src3496 : rows3496 = (r055680.drop 56).take 25 := by decide +kernel
theorem actual3496 (r : LabelGraph.Row) (hr : r ∈ rows3496) : r ∈ blockRows := by
  rw [src3496] at hr
  exact chunk55680 (mem_slice rfl hr)

private theorem src3497 : rows3497 = (r055680.drop 81).take 17 := by decide +kernel
theorem actual3497 (r : LabelGraph.Row) (hr : r ∈ rows3497) : r ∈ blockRows := by
  rw [src3497] at hr
  exact chunk55680 (mem_slice rfl hr)

private theorem src3498 : rows3498 = (r055680.drop 98).take 17 := by decide +kernel
theorem actual3498 (r : LabelGraph.Row) (hr : r ∈ rows3498) : r ∈ blockRows := by
  rw [src3498] at hr
  exact chunk55680 (mem_slice rfl hr)

private theorem src3499 : rows3499 = (r055680.drop 115).take 9 := by decide +kernel
theorem actual3499 (r : LabelGraph.Row) (hr : r ∈ rows3499) : r ∈ blockRows := by
  rw [src3499] at hr
  exact chunk55680 (mem_slice rfl hr)

private theorem src3500 : rows3500 = (r055680.drop 124).take 4 ++ (r055808.drop 0).take 5 := by decide +kernel
theorem actual3500 (r : LabelGraph.Row) (hr : r ∈ rows3500) : r ∈ blockRows := by
  rw [src3500] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk55680 (mem_slice rfl h)) (fun h => chunk55808 (mem_slice rfl h))

private theorem src3501 : rows3501 = (r055808.drop 5).take 1 := by decide +kernel
theorem actual3501 (r : LabelGraph.Row) (hr : r ∈ rows3501) : r ∈ blockRows := by
  rw [src3501] at hr
  exact chunk55808 (mem_slice rfl hr)

theorem refl0 : ∀ r ∈ rows0, ∃ q ∈ rows3501, MirrorRow r q :=
  reflectRow_reached rows0 rows3501 (by decide +kernel)

theorem refl1 : ∀ r ∈ rows1, ∃ q ∈ rows3500, MirrorRow r q :=
  reflectRow_reached rows1 rows3500 (by decide +kernel)

theorem refl2 : ∀ r ∈ rows2, ∃ q ∈ rows3499, MirrorRow r q :=
  reflectRow_reached rows2 rows3499 (by decide +kernel)

theorem refl3 : ∀ r ∈ rows3, ∃ q ∈ rows3498, MirrorRow r q :=
  reflectRow_reached rows3 rows3498 (by decide +kernel)

theorem refl4 : ∀ r ∈ rows4, ∃ q ∈ rows3497, MirrorRow r q :=
  reflectRow_reached rows4 rows3497 (by decide +kernel)

theorem refl5 : ∀ r ∈ rows5, ∃ q ∈ rows3496, MirrorRow r q :=
  reflectRow_reached rows5 rows3496 (by decide +kernel)

theorem refl6 : ∀ r ∈ rows6, ∃ q ∈ rows3495, MirrorRow r q :=
  reflectRow_reached rows6 rows3495 (by decide +kernel)

theorem refl7 : ∀ r ∈ rows7, ∃ q ∈ rows3494, MirrorRow r q :=
  reflectRow_reached rows7 rows3494 (by decide +kernel)

theorem refl8 : ∀ r ∈ rows8, ∃ q ∈ rows3493, MirrorRow r q :=
  reflectRow_reached rows8 rows3493 (by decide +kernel)

theorem refl9 : ∀ r ∈ rows9, ∃ q ∈ rows3492, MirrorRow r q :=
  reflectRow_reached rows9 rows3492 (by decide +kernel)

theorem refl10 : ∀ r ∈ rows10, ∃ q ∈ rows3491, MirrorRow r q :=
  reflectRow_reached rows10 rows3491 (by decide +kernel)

theorem refl11 : ∀ r ∈ rows11, ∃ q ∈ rows3490, MirrorRow r q :=
  reflectRow_reached rows11 rows3490 (by decide +kernel)

theorem refl12 : ∀ r ∈ rows12, ∃ q ∈ rows3489, MirrorRow r q :=
  reflectRow_reached rows12 rows3489 (by decide +kernel)

theorem refl13 : ∀ r ∈ rows13, ∃ q ∈ rows3488, MirrorRow r q :=
  reflectRow_reached rows13 rows3488 (by decide +kernel)

theorem refl14 : ∀ r ∈ rows14, ∃ q ∈ rows3487, MirrorRow r q :=
  reflectRow_reached rows14 rows3487 (by decide +kernel)

theorem refl15 : ∀ r ∈ rows15, ∃ q ∈ rows3486, MirrorRow r q :=
  reflectRow_reached rows15 rows3486 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair0 : RangePair 0 1 :=
  onePair 0 (pair_covered ret_all_complete scope ranks0 linked (by decide +kernel) 0 22 (by decide)
    rows0 rows3501 actual0 actual3501 refl0 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check0))

private theorem pair1 : RangePair 1 2 :=
  onePair 1 (pair_covered ret_all_complete scope ranks1 linked (by decide +kernel) 1 22 (by decide)
    rows1 rows3500 actual1 actual3500 refl1 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check1))

private theorem pair2 : RangePair 2 3 :=
  onePair 2 (pair_covered ret_all_complete scope ranks2 linked (by decide +kernel) 2 22 (by decide)
    rows2 rows3499 actual2 actual3499 refl2 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check2))

private theorem pair3 : RangePair 3 4 :=
  onePair 3 (pair_covered ret_all_complete scope ranks3 linked (by decide +kernel) 3 22 (by decide)
    rows3 rows3498 actual3 actual3498 refl3 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check3))

private theorem pair4 : RangePair 4 5 :=
  onePair 4 (pair_covered ret_all_complete scope ranks4 linked (by decide +kernel) 4 22 (by decide)
    rows4 rows3497 actual4 actual3497 refl4 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check4))

private theorem pair5 : RangePair 5 6 :=
  onePair 5 (pair_covered ret_all_complete scope ranks5 linked (by decide +kernel) 5 22 (by decide)
    rows5 rows3496 actual5 actual3496 refl5 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check5))

private theorem pair6 : RangePair 6 7 :=
  onePair 6 (pair_covered ret_all_complete scope ranks6 linked (by decide +kernel) 6 22 (by decide)
    rows6 rows3495 actual6 actual3495 refl6 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check6))

private theorem pair7 : RangePair 7 8 :=
  onePair 7 (pair_covered ret_all_complete scope ranks7 linked (by decide +kernel) 7 22 (by decide)
    rows7 rows3494 actual7 actual3494 refl7 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check7))

private theorem pair8 : RangePair 8 9 :=
  onePair 8 (pair_covered ret_all_complete scope ranks8 linked (by decide +kernel) 8 22 (by decide)
    rows8 rows3493 actual8 actual3493 refl8 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check8))

private theorem pair9 : RangePair 9 10 :=
  onePair 9 (pair_covered ret_all_complete scope ranks9 linked (by decide +kernel) 9 22 (by decide)
    rows9 rows3492 actual9 actual3492 refl9 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check9))

private theorem pair10 : RangePair 10 11 :=
  onePair 10 (pair_covered ret_all_complete scope ranks10 linked (by decide +kernel) 10 22 (by decide)
    rows10 rows3491 actual10 actual3491 refl10 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check10))

private theorem pair11 : RangePair 11 12 :=
  onePair 11 (pair_covered ret_all_complete scope ranks11 linked (by decide +kernel) 11 22 (by decide)
    rows11 rows3490 actual11 actual3490 refl11 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check11))

private theorem pair12 : RangePair 12 13 :=
  onePair 12 (pair_covered ret_all_complete scope ranks12 linked (by decide +kernel) 12 22 (by decide)
    rows12 rows3489 actual12 actual3489 refl12 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check12))

private theorem pair13 : RangePair 13 14 :=
  onePair 13 (pair_covered ret_all_complete scope ranks13 linked (by decide +kernel) 13 22 (by decide)
    rows13 rows3488 actual13 actual3488 refl13 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check13))

private theorem pair14 : RangePair 14 15 :=
  onePair 14 (pair_covered ret_all_complete scope ranks14 linked (by decide +kernel) 14 22 (by decide)
    rows14 rows3487 actual14 actual3487 refl14 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check14))

private theorem pair15 : RangePair 15 16 :=
  onePair 15 (pair_covered ret_all_complete scope ranks15 linked (by decide +kernel) 15 22 (by decide)
    rows15 rows3486 actual15 actual3486 refl15 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check15))

theorem complete : RangePair 0 16 := 
  (joinPair (joinPair (joinPair (joinPair pair0 pair1) (joinPair pair2 pair3)) (joinPair (joinPair pair4 pair5) (joinPair pair6 pair7))) (joinPair (joinPair (joinPair pair8 pair9) (joinPair pair10 pair11)) (joinPair (joinPair pair12 pair13) (joinPair pair14 pair15))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0000_0016
