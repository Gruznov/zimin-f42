import Zimin.F42.BlockCatalogue.UpperBlocks.B0038_0052.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0038_0052
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk640 {r : LabelGraph.Row} (h : r ∈ r000640) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk768 {r : LabelGraph.Row} (h : r ∈ r000768) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk896 {r : LabelGraph.Row} (h : r ∈ r000896) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1024 {r : LabelGraph.Row} (h : r ∈ r001024) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk54656 {r : LabelGraph.Row} (h : r ∈ r054656) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54784 {r : LabelGraph.Row} (h : r ∈ r054784) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54912 {r : LabelGraph.Row} (h : r ∈ r054912) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk55040 {r : LabelGraph.Row} (h : r ∈ r055040) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src38 : rows38 = (r000640.drop 110).take 18 ++ (r000768.drop 0).take 7 := by decide +kernel
theorem actual38 (r : LabelGraph.Row) (hr : r ∈ rows38) : r ∈ blockRows := by
  rw [src38] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk640 (mem_slice rfl h)) (fun h => chunk768 (mem_slice rfl h))

private theorem src39 : rows39 = (r000768.drop 7).take 25 := by decide +kernel
theorem actual39 (r : LabelGraph.Row) (hr : r ∈ rows39) : r ∈ blockRows := by
  rw [src39] at hr
  exact chunk768 (mem_slice rfl hr)

private theorem src40 : rows40 = (r000768.drop 32).take 25 := by decide +kernel
theorem actual40 (r : LabelGraph.Row) (hr : r ∈ rows40) : r ∈ blockRows := by
  rw [src40] at hr
  exact chunk768 (mem_slice rfl hr)

private theorem src41 : rows41 = (r000768.drop 57).take 17 := by decide +kernel
theorem actual41 (r : LabelGraph.Row) (hr : r ∈ rows41) : r ∈ blockRows := by
  rw [src41] at hr
  exact chunk768 (mem_slice rfl hr)

private theorem src42 : rows42 = (r000768.drop 74).take 17 := by decide +kernel
theorem actual42 (r : LabelGraph.Row) (hr : r ∈ rows42) : r ∈ blockRows := by
  rw [src42] at hr
  exact chunk768 (mem_slice rfl hr)

private theorem src43 : rows43 = (r000768.drop 91).take 17 := by decide +kernel
theorem actual43 (r : LabelGraph.Row) (hr : r ∈ rows43) : r ∈ blockRows := by
  rw [src43] at hr
  exact chunk768 (mem_slice rfl hr)

private theorem src44 : rows44 = (r000768.drop 108).take 17 := by decide +kernel
theorem actual44 (r : LabelGraph.Row) (hr : r ∈ rows44) : r ∈ blockRows := by
  rw [src44] at hr
  exact chunk768 (mem_slice rfl hr)

private theorem src45 : rows45 = (r000768.drop 125).take 3 ++ (r000896.drop 0).take 14 := by decide +kernel
theorem actual45 (r : LabelGraph.Row) (hr : r ∈ rows45) : r ∈ blockRows := by
  rw [src45] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk768 (mem_slice rfl h)) (fun h => chunk896 (mem_slice rfl h))

private theorem src46 : rows46 = (r000896.drop 14).take 25 := by decide +kernel
theorem actual46 (r : LabelGraph.Row) (hr : r ∈ rows46) : r ∈ blockRows := by
  rw [src46] at hr
  exact chunk896 (mem_slice rfl hr)

private theorem src47 : rows47 = (r000896.drop 39).take 25 := by decide +kernel
theorem actual47 (r : LabelGraph.Row) (hr : r ∈ rows47) : r ∈ blockRows := by
  rw [src47] at hr
  exact chunk896 (mem_slice rfl hr)

private theorem src48 : rows48 = (r000896.drop 64).take 25 := by decide +kernel
theorem actual48 (r : LabelGraph.Row) (hr : r ∈ rows48) : r ∈ blockRows := by
  rw [src48] at hr
  exact chunk896 (mem_slice rfl hr)

private theorem src49 : rows49 = (r000896.drop 89).take 25 := by decide +kernel
theorem actual49 (r : LabelGraph.Row) (hr : r ∈ rows49) : r ∈ blockRows := by
  rw [src49] at hr
  exact chunk896 (mem_slice rfl hr)

private theorem src50 : rows50 = (r000896.drop 114).take 14 ++ (r001024.drop 0).take 11 := by decide +kernel
theorem actual50 (r : LabelGraph.Row) (hr : r ∈ rows50) : r ∈ blockRows := by
  rw [src50] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk896 (mem_slice rfl h)) (fun h => chunk1024 (mem_slice rfl h))

private theorem src51 : rows51 = (r001024.drop 11).take 25 := by decide +kernel
theorem actual51 (r : LabelGraph.Row) (hr : r ∈ rows51) : r ∈ blockRows := by
  rw [src51] at hr
  exact chunk1024 (mem_slice rfl hr)

private theorem src3450 : rows3450 = (r054656.drop 98).take 25 := by decide +kernel
theorem actual3450 (r : LabelGraph.Row) (hr : r ∈ rows3450) : r ∈ blockRows := by
  rw [src3450] at hr
  exact chunk54656 (mem_slice rfl hr)

private theorem src3451 : rows3451 = (r054656.drop 123).take 5 ++ (r054784.drop 0).take 20 := by decide +kernel
theorem actual3451 (r : LabelGraph.Row) (hr : r ∈ rows3451) : r ∈ blockRows := by
  rw [src3451] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk54656 (mem_slice rfl h)) (fun h => chunk54784 (mem_slice rfl h))

private theorem src3452 : rows3452 = (r054784.drop 20).take 25 := by decide +kernel
theorem actual3452 (r : LabelGraph.Row) (hr : r ∈ rows3452) : r ∈ blockRows := by
  rw [src3452] at hr
  exact chunk54784 (mem_slice rfl hr)

private theorem src3453 : rows3453 = (r054784.drop 45).take 25 := by decide +kernel
theorem actual3453 (r : LabelGraph.Row) (hr : r ∈ rows3453) : r ∈ blockRows := by
  rw [src3453] at hr
  exact chunk54784 (mem_slice rfl hr)

private theorem src3454 : rows3454 = (r054784.drop 70).take 25 := by decide +kernel
theorem actual3454 (r : LabelGraph.Row) (hr : r ∈ rows3454) : r ∈ blockRows := by
  rw [src3454] at hr
  exact chunk54784 (mem_slice rfl hr)

private theorem src3455 : rows3455 = (r054784.drop 95).take 25 := by decide +kernel
theorem actual3455 (r : LabelGraph.Row) (hr : r ∈ rows3455) : r ∈ blockRows := by
  rw [src3455] at hr
  exact chunk54784 (mem_slice rfl hr)

private theorem src3456 : rows3456 = (r054784.drop 120).take 8 ++ (r054912.drop 0).take 9 := by decide +kernel
theorem actual3456 (r : LabelGraph.Row) (hr : r ∈ rows3456) : r ∈ blockRows := by
  rw [src3456] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk54784 (mem_slice rfl h)) (fun h => chunk54912 (mem_slice rfl h))

private theorem src3457 : rows3457 = (r054912.drop 9).take 17 := by decide +kernel
theorem actual3457 (r : LabelGraph.Row) (hr : r ∈ rows3457) : r ∈ blockRows := by
  rw [src3457] at hr
  exact chunk54912 (mem_slice rfl hr)

private theorem src3458 : rows3458 = (r054912.drop 26).take 17 := by decide +kernel
theorem actual3458 (r : LabelGraph.Row) (hr : r ∈ rows3458) : r ∈ blockRows := by
  rw [src3458] at hr
  exact chunk54912 (mem_slice rfl hr)

private theorem src3459 : rows3459 = (r054912.drop 43).take 17 := by decide +kernel
theorem actual3459 (r : LabelGraph.Row) (hr : r ∈ rows3459) : r ∈ blockRows := by
  rw [src3459] at hr
  exact chunk54912 (mem_slice rfl hr)

private theorem src3460 : rows3460 = (r054912.drop 60).take 17 := by decide +kernel
theorem actual3460 (r : LabelGraph.Row) (hr : r ∈ rows3460) : r ∈ blockRows := by
  rw [src3460] at hr
  exact chunk54912 (mem_slice rfl hr)

private theorem src3461 : rows3461 = (r054912.drop 77).take 25 := by decide +kernel
theorem actual3461 (r : LabelGraph.Row) (hr : r ∈ rows3461) : r ∈ blockRows := by
  rw [src3461] at hr
  exact chunk54912 (mem_slice rfl hr)

private theorem src3462 : rows3462 = (r054912.drop 102).take 25 := by decide +kernel
theorem actual3462 (r : LabelGraph.Row) (hr : r ∈ rows3462) : r ∈ blockRows := by
  rw [src3462] at hr
  exact chunk54912 (mem_slice rfl hr)

private theorem src3463 : rows3463 = (r054912.drop 127).take 1 ++ (r055040.drop 0).take 24 := by decide +kernel
theorem actual3463 (r : LabelGraph.Row) (hr : r ∈ rows3463) : r ∈ blockRows := by
  rw [src3463] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk54912 (mem_slice rfl h)) (fun h => chunk55040 (mem_slice rfl h))

theorem refl38 : ∀ r ∈ rows38, ∃ q ∈ rows3463, MirrorRow r q :=
  reflectRow_reached rows38 rows3463 (by decide +kernel)

theorem refl39 : ∀ r ∈ rows39, ∃ q ∈ rows3462, MirrorRow r q :=
  reflectRow_reached rows39 rows3462 (by decide +kernel)

theorem refl40 : ∀ r ∈ rows40, ∃ q ∈ rows3461, MirrorRow r q :=
  reflectRow_reached rows40 rows3461 (by decide +kernel)

theorem refl41 : ∀ r ∈ rows41, ∃ q ∈ rows3460, MirrorRow r q :=
  reflectRow_reached rows41 rows3460 (by decide +kernel)

theorem refl42 : ∀ r ∈ rows42, ∃ q ∈ rows3459, MirrorRow r q :=
  reflectRow_reached rows42 rows3459 (by decide +kernel)

theorem refl43 : ∀ r ∈ rows43, ∃ q ∈ rows3458, MirrorRow r q :=
  reflectRow_reached rows43 rows3458 (by decide +kernel)

theorem refl44 : ∀ r ∈ rows44, ∃ q ∈ rows3457, MirrorRow r q :=
  reflectRow_reached rows44 rows3457 (by decide +kernel)

theorem refl45 : ∀ r ∈ rows45, ∃ q ∈ rows3456, MirrorRow r q :=
  reflectRow_reached rows45 rows3456 (by decide +kernel)

theorem refl46 : ∀ r ∈ rows46, ∃ q ∈ rows3455, MirrorRow r q :=
  reflectRow_reached rows46 rows3455 (by decide +kernel)

theorem refl47 : ∀ r ∈ rows47, ∃ q ∈ rows3454, MirrorRow r q :=
  reflectRow_reached rows47 rows3454 (by decide +kernel)

theorem refl48 : ∀ r ∈ rows48, ∃ q ∈ rows3453, MirrorRow r q :=
  reflectRow_reached rows48 rows3453 (by decide +kernel)

theorem refl49 : ∀ r ∈ rows49, ∃ q ∈ rows3452, MirrorRow r q :=
  reflectRow_reached rows49 rows3452 (by decide +kernel)

theorem refl50 : ∀ r ∈ rows50, ∃ q ∈ rows3451, MirrorRow r q :=
  reflectRow_reached rows50 rows3451 (by decide +kernel)

theorem refl51 : ∀ r ∈ rows51, ∃ q ∈ rows3450, MirrorRow r q :=
  reflectRow_reached rows51 rows3450 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair38 : RangePair 38 39 :=
  onePair 38 (pair_covered ret_all_complete scope ranks38 linked (by decide +kernel) 38 22 (by decide)
    rows38 rows3463 actual38 actual3463 refl38 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check38))

private theorem pair39 : RangePair 39 40 :=
  onePair 39 (pair_covered ret_all_complete scope ranks39 linked (by decide +kernel) 39 22 (by decide)
    rows39 rows3462 actual39 actual3462 refl39 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check39))

private theorem pair40 : RangePair 40 41 :=
  onePair 40 (pair_covered ret_all_complete scope ranks40 linked (by decide +kernel) 40 22 (by decide)
    rows40 rows3461 actual40 actual3461 refl40 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check40))

private theorem pair41 : RangePair 41 42 :=
  onePair 41 (pair_covered ret_all_complete scope ranks41 linked (by decide +kernel) 41 22 (by decide)
    rows41 rows3460 actual41 actual3460 refl41 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check41))

private theorem pair42 : RangePair 42 43 :=
  onePair 42 (pair_covered ret_all_complete scope ranks42 linked (by decide +kernel) 42 22 (by decide)
    rows42 rows3459 actual42 actual3459 refl42 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check42))

private theorem pair43 : RangePair 43 44 :=
  onePair 43 (pair_covered ret_all_complete scope ranks43 linked (by decide +kernel) 43 22 (by decide)
    rows43 rows3458 actual43 actual3458 refl43 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check43))

private theorem pair44 : RangePair 44 45 :=
  onePair 44 (pair_covered ret_all_complete scope ranks44 linked (by decide +kernel) 44 22 (by decide)
    rows44 rows3457 actual44 actual3457 refl44 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check44))

private theorem pair45 : RangePair 45 46 :=
  onePair 45 (pair_covered ret_all_complete scope ranks45 linked (by decide +kernel) 45 22 (by decide)
    rows45 rows3456 actual45 actual3456 refl45 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check45))

private theorem pair46 : RangePair 46 47 :=
  onePair 46 (pair_covered ret_all_complete scope ranks46 linked (by decide +kernel) 46 22 (by decide)
    rows46 rows3455 actual46 actual3455 refl46 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check46))

private theorem pair47 : RangePair 47 48 :=
  onePair 47 (pair_covered ret_all_complete scope ranks47 linked (by decide +kernel) 47 22 (by decide)
    rows47 rows3454 actual47 actual3454 refl47 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check47))

private theorem pair48 : RangePair 48 49 :=
  onePair 48 (pair_covered ret_all_complete scope ranks48 linked (by decide +kernel) 48 22 (by decide)
    rows48 rows3453 actual48 actual3453 refl48 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check48))

private theorem pair49 : RangePair 49 50 :=
  onePair 49 (pair_covered ret_all_complete scope ranks49 linked (by decide +kernel) 49 22 (by decide)
    rows49 rows3452 actual49 actual3452 refl49 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check49))

private theorem pair50 : RangePair 50 51 :=
  onePair 50 (pair_covered ret_all_complete scope ranks50 linked (by decide +kernel) 50 22 (by decide)
    rows50 rows3451 actual50 actual3451 refl50 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check50))

private theorem pair51 : RangePair 51 52 :=
  onePair 51 (pair_covered ret_all_complete scope ranks51 linked (by decide +kernel) 51 22 (by decide)
    rows51 rows3450 actual51 actual3450 refl51 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check51))

theorem complete : RangePair 38 52 := 
  (joinPair (joinPair (joinPair pair38 (joinPair pair39 pair40)) (joinPair (joinPair pair41 pair42) (joinPair pair43 pair44))) (joinPair (joinPair pair45 (joinPair pair46 pair47)) (joinPair (joinPair pair48 pair49) (joinPair pair50 pair51))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0038_0052
