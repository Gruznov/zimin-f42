import Zimin.F42.BlockCatalogue.UpperBlocks.B0127_0144.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0127_0144
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk2560 {r : LabelGraph.Row} (h : r ∈ r002560) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2688 {r : LabelGraph.Row} (h : r ∈ r002688) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2816 {r : LabelGraph.Row} (h : r ∈ r002816) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2944 {r : LabelGraph.Row} (h : r ∈ r002944) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk52736 {r : LabelGraph.Row} (h : r ∈ r052736) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52864 {r : LabelGraph.Row} (h : r ∈ r052864) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52992 {r : LabelGraph.Row} (h : r ∈ r052992) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk53120 {r : LabelGraph.Row} (h : r ∈ r053120) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src127 : rows127 = (r002560.drop 119).take 9 ++ (r002688.drop 0).take 8 := by decide +kernel
theorem actual127 (r : LabelGraph.Row) (hr : r ∈ rows127) : r ∈ blockRows := by
  rw [src127] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2560 (mem_slice rfl h)) (fun h => chunk2688 (mem_slice rfl h))

private theorem src128 : rows128 = (r002688.drop 8).take 25 := by decide +kernel
theorem actual128 (r : LabelGraph.Row) (hr : r ∈ rows128) : r ∈ blockRows := by
  rw [src128] at hr
  exact chunk2688 (mem_slice rfl hr)

private theorem src129 : rows129 = (r002688.drop 33).take 25 := by decide +kernel
theorem actual129 (r : LabelGraph.Row) (hr : r ∈ rows129) : r ∈ blockRows := by
  rw [src129] at hr
  exact chunk2688 (mem_slice rfl hr)

private theorem src130 : rows130 = (r002688.drop 58).take 9 := by decide +kernel
theorem actual130 (r : LabelGraph.Row) (hr : r ∈ rows130) : r ∈ blockRows := by
  rw [src130] at hr
  exact chunk2688 (mem_slice rfl hr)

private theorem src131 : rows131 = (r002688.drop 67).take 17 := by decide +kernel
theorem actual131 (r : LabelGraph.Row) (hr : r ∈ rows131) : r ∈ blockRows := by
  rw [src131] at hr
  exact chunk2688 (mem_slice rfl hr)

private theorem src132 : rows132 = (r002688.drop 84).take 17 := by decide +kernel
theorem actual132 (r : LabelGraph.Row) (hr : r ∈ rows132) : r ∈ blockRows := by
  rw [src132] at hr
  exact chunk2688 (mem_slice rfl hr)

private theorem src133 : rows133 = (r002688.drop 101).take 25 := by decide +kernel
theorem actual133 (r : LabelGraph.Row) (hr : r ∈ rows133) : r ∈ blockRows := by
  rw [src133] at hr
  exact chunk2688 (mem_slice rfl hr)

private theorem src134 : rows134 = (r002688.drop 126).take 2 ++ (r002816.drop 0).take 23 := by decide +kernel
theorem actual134 (r : LabelGraph.Row) (hr : r ∈ rows134) : r ∈ blockRows := by
  rw [src134] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2688 (mem_slice rfl h)) (fun h => chunk2816 (mem_slice rfl h))

private theorem src135 : rows135 = (r002816.drop 23).take 25 := by decide +kernel
theorem actual135 (r : LabelGraph.Row) (hr : r ∈ rows135) : r ∈ blockRows := by
  rw [src135] at hr
  exact chunk2816 (mem_slice rfl hr)

private theorem src136 : rows136 = (r002816.drop 48).take 25 := by decide +kernel
theorem actual136 (r : LabelGraph.Row) (hr : r ∈ rows136) : r ∈ blockRows := by
  rw [src136] at hr
  exact chunk2816 (mem_slice rfl hr)

private theorem src137 : rows137 = (r002816.drop 73).take 17 := by decide +kernel
theorem actual137 (r : LabelGraph.Row) (hr : r ∈ rows137) : r ∈ blockRows := by
  rw [src137] at hr
  exact chunk2816 (mem_slice rfl hr)

private theorem src138 : rows138 = (r002816.drop 90).take 17 := by decide +kernel
theorem actual138 (r : LabelGraph.Row) (hr : r ∈ rows138) : r ∈ blockRows := by
  rw [src138] at hr
  exact chunk2816 (mem_slice rfl hr)

private theorem src139 : rows139 = (r002816.drop 107).take 17 := by decide +kernel
theorem actual139 (r : LabelGraph.Row) (hr : r ∈ rows139) : r ∈ blockRows := by
  rw [src139] at hr
  exact chunk2816 (mem_slice rfl hr)

private theorem src140 : rows140 = (r002816.drop 124).take 4 ++ (r002944.drop 0).take 13 := by decide +kernel
theorem actual140 (r : LabelGraph.Row) (hr : r ∈ rows140) : r ∈ blockRows := by
  rw [src140] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2816 (mem_slice rfl h)) (fun h => chunk2944 (mem_slice rfl h))

private theorem src141 : rows141 = (r002944.drop 13).take 17 := by decide +kernel
theorem actual141 (r : LabelGraph.Row) (hr : r ∈ rows141) : r ∈ blockRows := by
  rw [src141] at hr
  exact chunk2944 (mem_slice rfl hr)

private theorem src142 : rows142 = (r002944.drop 30).take 25 := by decide +kernel
theorem actual142 (r : LabelGraph.Row) (hr : r ∈ rows142) : r ∈ blockRows := by
  rw [src142] at hr
  exact chunk2944 (mem_slice rfl hr)

private theorem src143 : rows143 = (r002944.drop 55).take 25 := by decide +kernel
theorem actual143 (r : LabelGraph.Row) (hr : r ∈ rows143) : r ∈ blockRows := by
  rw [src143] at hr
  exact chunk2944 (mem_slice rfl hr)

private theorem src3358 : rows3358 = (r052736.drop 54).take 25 := by decide +kernel
theorem actual3358 (r : LabelGraph.Row) (hr : r ∈ rows3358) : r ∈ blockRows := by
  rw [src3358] at hr
  exact chunk52736 (mem_slice rfl hr)

private theorem src3359 : rows3359 = (r052736.drop 79).take 25 := by decide +kernel
theorem actual3359 (r : LabelGraph.Row) (hr : r ∈ rows3359) : r ∈ blockRows := by
  rw [src3359] at hr
  exact chunk52736 (mem_slice rfl hr)

private theorem src3360 : rows3360 = (r052736.drop 104).take 17 := by decide +kernel
theorem actual3360 (r : LabelGraph.Row) (hr : r ∈ rows3360) : r ∈ blockRows := by
  rw [src3360] at hr
  exact chunk52736 (mem_slice rfl hr)

private theorem src3361 : rows3361 = (r052736.drop 121).take 7 ++ (r052864.drop 0).take 10 := by decide +kernel
theorem actual3361 (r : LabelGraph.Row) (hr : r ∈ rows3361) : r ∈ blockRows := by
  rw [src3361] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52736 (mem_slice rfl h)) (fun h => chunk52864 (mem_slice rfl h))

private theorem src3362 : rows3362 = (r052864.drop 10).take 17 := by decide +kernel
theorem actual3362 (r : LabelGraph.Row) (hr : r ∈ rows3362) : r ∈ blockRows := by
  rw [src3362] at hr
  exact chunk52864 (mem_slice rfl hr)

private theorem src3363 : rows3363 = (r052864.drop 27).take 17 := by decide +kernel
theorem actual3363 (r : LabelGraph.Row) (hr : r ∈ rows3363) : r ∈ blockRows := by
  rw [src3363] at hr
  exact chunk52864 (mem_slice rfl hr)

private theorem src3364 : rows3364 = (r052864.drop 44).take 17 := by decide +kernel
theorem actual3364 (r : LabelGraph.Row) (hr : r ∈ rows3364) : r ∈ blockRows := by
  rw [src3364] at hr
  exact chunk52864 (mem_slice rfl hr)

private theorem src3365 : rows3365 = (r052864.drop 61).take 25 := by decide +kernel
theorem actual3365 (r : LabelGraph.Row) (hr : r ∈ rows3365) : r ∈ blockRows := by
  rw [src3365] at hr
  exact chunk52864 (mem_slice rfl hr)

private theorem src3366 : rows3366 = (r052864.drop 86).take 25 := by decide +kernel
theorem actual3366 (r : LabelGraph.Row) (hr : r ∈ rows3366) : r ∈ blockRows := by
  rw [src3366] at hr
  exact chunk52864 (mem_slice rfl hr)

private theorem src3367 : rows3367 = (r052864.drop 111).take 17 ++ (r052992.drop 0).take 8 := by decide +kernel
theorem actual3367 (r : LabelGraph.Row) (hr : r ∈ rows3367) : r ∈ blockRows := by
  rw [src3367] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52864 (mem_slice rfl h)) (fun h => chunk52992 (mem_slice rfl h))

private theorem src3368 : rows3368 = (r052992.drop 8).take 25 := by decide +kernel
theorem actual3368 (r : LabelGraph.Row) (hr : r ∈ rows3368) : r ∈ blockRows := by
  rw [src3368] at hr
  exact chunk52992 (mem_slice rfl hr)

private theorem src3369 : rows3369 = (r052992.drop 33).take 17 := by decide +kernel
theorem actual3369 (r : LabelGraph.Row) (hr : r ∈ rows3369) : r ∈ blockRows := by
  rw [src3369] at hr
  exact chunk52992 (mem_slice rfl hr)

private theorem src3370 : rows3370 = (r052992.drop 50).take 17 := by decide +kernel
theorem actual3370 (r : LabelGraph.Row) (hr : r ∈ rows3370) : r ∈ blockRows := by
  rw [src3370] at hr
  exact chunk52992 (mem_slice rfl hr)

private theorem src3371 : rows3371 = (r052992.drop 67).take 9 := by decide +kernel
theorem actual3371 (r : LabelGraph.Row) (hr : r ∈ rows3371) : r ∈ blockRows := by
  rw [src3371] at hr
  exact chunk52992 (mem_slice rfl hr)

private theorem src3372 : rows3372 = (r052992.drop 76).take 25 := by decide +kernel
theorem actual3372 (r : LabelGraph.Row) (hr : r ∈ rows3372) : r ∈ blockRows := by
  rw [src3372] at hr
  exact chunk52992 (mem_slice rfl hr)

private theorem src3373 : rows3373 = (r052992.drop 101).take 25 := by decide +kernel
theorem actual3373 (r : LabelGraph.Row) (hr : r ∈ rows3373) : r ∈ blockRows := by
  rw [src3373] at hr
  exact chunk52992 (mem_slice rfl hr)

private theorem src3374 : rows3374 = (r052992.drop 126).take 2 ++ (r053120.drop 0).take 15 := by decide +kernel
theorem actual3374 (r : LabelGraph.Row) (hr : r ∈ rows3374) : r ∈ blockRows := by
  rw [src3374] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52992 (mem_slice rfl h)) (fun h => chunk53120 (mem_slice rfl h))

theorem refl127 : ∀ r ∈ rows127, ∃ q ∈ rows3374, MirrorRow r q :=
  reflectRow_reached rows127 rows3374 (by decide +kernel)

theorem refl128 : ∀ r ∈ rows128, ∃ q ∈ rows3373, MirrorRow r q :=
  reflectRow_reached rows128 rows3373 (by decide +kernel)

theorem refl129 : ∀ r ∈ rows129, ∃ q ∈ rows3372, MirrorRow r q :=
  reflectRow_reached rows129 rows3372 (by decide +kernel)

theorem refl130 : ∀ r ∈ rows130, ∃ q ∈ rows3371, MirrorRow r q :=
  reflectRow_reached rows130 rows3371 (by decide +kernel)

theorem refl131 : ∀ r ∈ rows131, ∃ q ∈ rows3370, MirrorRow r q :=
  reflectRow_reached rows131 rows3370 (by decide +kernel)

theorem refl132 : ∀ r ∈ rows132, ∃ q ∈ rows3369, MirrorRow r q :=
  reflectRow_reached rows132 rows3369 (by decide +kernel)

theorem refl133 : ∀ r ∈ rows133, ∃ q ∈ rows3368, MirrorRow r q :=
  reflectRow_reached rows133 rows3368 (by decide +kernel)

theorem refl134 : ∀ r ∈ rows134, ∃ q ∈ rows3367, MirrorRow r q :=
  reflectRow_reached rows134 rows3367 (by decide +kernel)

theorem refl135 : ∀ r ∈ rows135, ∃ q ∈ rows3366, MirrorRow r q :=
  reflectRow_reached rows135 rows3366 (by decide +kernel)

theorem refl136 : ∀ r ∈ rows136, ∃ q ∈ rows3365, MirrorRow r q :=
  reflectRow_reached rows136 rows3365 (by decide +kernel)

theorem refl137 : ∀ r ∈ rows137, ∃ q ∈ rows3364, MirrorRow r q :=
  reflectRow_reached rows137 rows3364 (by decide +kernel)

theorem refl138 : ∀ r ∈ rows138, ∃ q ∈ rows3363, MirrorRow r q :=
  reflectRow_reached rows138 rows3363 (by decide +kernel)

theorem refl139 : ∀ r ∈ rows139, ∃ q ∈ rows3362, MirrorRow r q :=
  reflectRow_reached rows139 rows3362 (by decide +kernel)

theorem refl140 : ∀ r ∈ rows140, ∃ q ∈ rows3361, MirrorRow r q :=
  reflectRow_reached rows140 rows3361 (by decide +kernel)

theorem refl141 : ∀ r ∈ rows141, ∃ q ∈ rows3360, MirrorRow r q :=
  reflectRow_reached rows141 rows3360 (by decide +kernel)

theorem refl142 : ∀ r ∈ rows142, ∃ q ∈ rows3359, MirrorRow r q :=
  reflectRow_reached rows142 rows3359 (by decide +kernel)

theorem refl143 : ∀ r ∈ rows143, ∃ q ∈ rows3358, MirrorRow r q :=
  reflectRow_reached rows143 rows3358 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair127 : RangePair 127 128 :=
  onePair 127 (pair_covered ret_all_complete scope ranks127 linked (by decide +kernel) 127 22 (by decide)
    rows127 rows3374 actual127 actual3374 refl127 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check127))

private theorem pair128 : RangePair 128 129 :=
  onePair 128 (pair_covered ret_all_complete scope ranks128 linked (by decide +kernel) 128 22 (by decide)
    rows128 rows3373 actual128 actual3373 refl128 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check128))

private theorem pair129 : RangePair 129 130 :=
  onePair 129 (pair_covered ret_all_complete scope ranks129 linked (by decide +kernel) 129 22 (by decide)
    rows129 rows3372 actual129 actual3372 refl129 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check129))

private theorem pair130 : RangePair 130 131 :=
  onePair 130 (pair_covered ret_all_complete scope ranks130 linked (by decide +kernel) 130 22 (by decide)
    rows130 rows3371 actual130 actual3371 refl130 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check130))

private theorem pair131 : RangePair 131 132 :=
  onePair 131 (pair_covered ret_all_complete scope ranks131 linked (by decide +kernel) 131 22 (by decide)
    rows131 rows3370 actual131 actual3370 refl131 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check131))

private theorem pair132 : RangePair 132 133 :=
  onePair 132 (pair_covered ret_all_complete scope ranks132 linked (by decide +kernel) 132 22 (by decide)
    rows132 rows3369 actual132 actual3369 refl132 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check132))

private theorem pair133 : RangePair 133 134 :=
  onePair 133 (pair_covered ret_all_complete scope ranks133 linked (by decide +kernel) 133 22 (by decide)
    rows133 rows3368 actual133 actual3368 refl133 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check133))

private theorem pair134 : RangePair 134 135 :=
  onePair 134 (pair_covered ret_all_complete scope ranks134 linked (by decide +kernel) 134 22 (by decide)
    rows134 rows3367 actual134 actual3367 refl134 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check134))

private theorem pair135 : RangePair 135 136 :=
  onePair 135 (pair_covered ret_all_complete scope ranks135 linked (by decide +kernel) 135 22 (by decide)
    rows135 rows3366 actual135 actual3366 refl135 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check135))

private theorem pair136 : RangePair 136 137 :=
  onePair 136 (pair_covered ret_all_complete scope ranks136 linked (by decide +kernel) 136 22 (by decide)
    rows136 rows3365 actual136 actual3365 refl136 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check136))

private theorem pair137 : RangePair 137 138 :=
  onePair 137 (pair_covered ret_all_complete scope ranks137 linked (by decide +kernel) 137 22 (by decide)
    rows137 rows3364 actual137 actual3364 refl137 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check137))

private theorem pair138 : RangePair 138 139 :=
  onePair 138 (pair_covered ret_all_complete scope ranks138 linked (by decide +kernel) 138 22 (by decide)
    rows138 rows3363 actual138 actual3363 refl138 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check138))

private theorem pair139 : RangePair 139 140 :=
  onePair 139 (pair_covered ret_all_complete scope ranks139 linked (by decide +kernel) 139 22 (by decide)
    rows139 rows3362 actual139 actual3362 refl139 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check139))

private theorem pair140 : RangePair 140 141 :=
  onePair 140 (pair_covered ret_all_complete scope ranks140 linked (by decide +kernel) 140 22 (by decide)
    rows140 rows3361 actual140 actual3361 refl140 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check140))

private theorem pair141 : RangePair 141 142 :=
  onePair 141 (pair_covered ret_all_complete scope ranks141 linked (by decide +kernel) 141 22 (by decide)
    rows141 rows3360 actual141 actual3360 refl141 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check141))

private theorem pair142 : RangePair 142 143 :=
  onePair 142 (pair_covered ret_all_complete scope ranks142 linked (by decide +kernel) 142 22 (by decide)
    rows142 rows3359 actual142 actual3359 refl142 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check142))

private theorem pair143 : RangePair 143 144 :=
  onePair 143 (pair_covered ret_all_complete scope ranks143 linked (by decide +kernel) 143 22 (by decide)
    rows143 rows3358 actual143 actual3358 refl143 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check143))

theorem complete : RangePair 127 144 := 
  (joinPair (joinPair (joinPair (joinPair pair127 pair128) (joinPair pair129 pair130)) (joinPair (joinPair pair131 pair132) (joinPair pair133 pair134))) (joinPair (joinPair (joinPair pair135 pair136) (joinPair pair137 pair138)) (joinPair (joinPair pair139 pair140) (joinPair pair141 (joinPair pair142 pair143)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0127_0144
