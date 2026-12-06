import Zimin.F42.BlockCatalogue.UpperBlocks.B0144_0157.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0144_0157
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk2944 {r : LabelGraph.Row} (h : r ∈ r002944) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3072 {r : LabelGraph.Row} (h : r ∈ r003072) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3200 {r : LabelGraph.Row} (h : r ∈ r003200) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk52480 {r : LabelGraph.Row} (h : r ∈ r052480) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52608 {r : LabelGraph.Row} (h : r ∈ r052608) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52736 {r : LabelGraph.Row} (h : r ∈ r052736) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src144 : rows144 = (r002944.drop 80).take 25 := by decide +kernel
theorem actual144 (r : LabelGraph.Row) (hr : r ∈ rows144) : r ∈ blockRows := by
  rw [src144] at hr
  exact chunk2944 (mem_slice rfl hr)

private theorem src145 : rows145 = (r002944.drop 105).take 23 ++ (r003072.drop 0).take 2 := by decide +kernel
theorem actual145 (r : LabelGraph.Row) (hr : r ∈ rows145) : r ∈ blockRows := by
  rw [src145] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2944 (mem_slice rfl h)) (fun h => chunk3072 (mem_slice rfl h))

private theorem src146 : rows146 = (r003072.drop 2).take 25 := by decide +kernel
theorem actual146 (r : LabelGraph.Row) (hr : r ∈ rows146) : r ∈ blockRows := by
  rw [src146] at hr
  exact chunk3072 (mem_slice rfl hr)

private theorem src147 : rows147 = (r003072.drop 27).take 25 := by decide +kernel
theorem actual147 (r : LabelGraph.Row) (hr : r ∈ rows147) : r ∈ blockRows := by
  rw [src147] at hr
  exact chunk3072 (mem_slice rfl hr)

private theorem src148 : rows148 = (r003072.drop 52).take 25 := by decide +kernel
theorem actual148 (r : LabelGraph.Row) (hr : r ∈ rows148) : r ∈ blockRows := by
  rw [src148] at hr
  exact chunk3072 (mem_slice rfl hr)

private theorem src149 : rows149 = (r003072.drop 77).take 25 := by decide +kernel
theorem actual149 (r : LabelGraph.Row) (hr : r ∈ rows149) : r ∈ blockRows := by
  rw [src149] at hr
  exact chunk3072 (mem_slice rfl hr)

private theorem src150 : rows150 = (r003072.drop 102).take 9 := by decide +kernel
theorem actual150 (r : LabelGraph.Row) (hr : r ∈ rows150) : r ∈ blockRows := by
  rw [src150] at hr
  exact chunk3072 (mem_slice rfl hr)

private theorem src151 : rows151 = (r003072.drop 111).take 17 := by decide +kernel
theorem actual151 (r : LabelGraph.Row) (hr : r ∈ rows151) : r ∈ blockRows := by
  rw [src151] at hr
  exact chunk3072 (mem_slice rfl hr)

private theorem src152 : rows152 = (r003200.drop 0).take 17 := by decide +kernel
theorem actual152 (r : LabelGraph.Row) (hr : r ∈ rows152) : r ∈ blockRows := by
  rw [src152] at hr
  exact chunk3200 (mem_slice rfl hr)

private theorem src153 : rows153 = (r003200.drop 17).take 25 := by decide +kernel
theorem actual153 (r : LabelGraph.Row) (hr : r ∈ rows153) : r ∈ blockRows := by
  rw [src153] at hr
  exact chunk3200 (mem_slice rfl hr)

private theorem src154 : rows154 = (r003200.drop 42).take 25 := by decide +kernel
theorem actual154 (r : LabelGraph.Row) (hr : r ∈ rows154) : r ∈ blockRows := by
  rw [src154] at hr
  exact chunk3200 (mem_slice rfl hr)

private theorem src155 : rows155 = (r003200.drop 67).take 25 := by decide +kernel
theorem actual155 (r : LabelGraph.Row) (hr : r ∈ rows155) : r ∈ blockRows := by
  rw [src155] at hr
  exact chunk3200 (mem_slice rfl hr)

private theorem src156 : rows156 = (r003200.drop 92).take 25 := by decide +kernel
theorem actual156 (r : LabelGraph.Row) (hr : r ∈ rows156) : r ∈ blockRows := by
  rw [src156] at hr
  exact chunk3200 (mem_slice rfl hr)

private theorem src3345 : rows3345 = (r052480.drop 17).take 25 := by decide +kernel
theorem actual3345 (r : LabelGraph.Row) (hr : r ∈ rows3345) : r ∈ blockRows := by
  rw [src3345] at hr
  exact chunk52480 (mem_slice rfl hr)

private theorem src3346 : rows3346 = (r052480.drop 42).take 25 := by decide +kernel
theorem actual3346 (r : LabelGraph.Row) (hr : r ∈ rows3346) : r ∈ blockRows := by
  rw [src3346] at hr
  exact chunk52480 (mem_slice rfl hr)

private theorem src3347 : rows3347 = (r052480.drop 67).take 25 := by decide +kernel
theorem actual3347 (r : LabelGraph.Row) (hr : r ∈ rows3347) : r ∈ blockRows := by
  rw [src3347] at hr
  exact chunk52480 (mem_slice rfl hr)

private theorem src3348 : rows3348 = (r052480.drop 92).take 25 := by decide +kernel
theorem actual3348 (r : LabelGraph.Row) (hr : r ∈ rows3348) : r ∈ blockRows := by
  rw [src3348] at hr
  exact chunk52480 (mem_slice rfl hr)

private theorem src3349 : rows3349 = (r052480.drop 117).take 11 ++ (r052608.drop 0).take 6 := by decide +kernel
theorem actual3349 (r : LabelGraph.Row) (hr : r ∈ rows3349) : r ∈ blockRows := by
  rw [src3349] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52480 (mem_slice rfl h)) (fun h => chunk52608 (mem_slice rfl h))

private theorem src3350 : rows3350 = (r052608.drop 6).take 17 := by decide +kernel
theorem actual3350 (r : LabelGraph.Row) (hr : r ∈ rows3350) : r ∈ blockRows := by
  rw [src3350] at hr
  exact chunk52608 (mem_slice rfl hr)

private theorem src3351 : rows3351 = (r052608.drop 23).take 9 := by decide +kernel
theorem actual3351 (r : LabelGraph.Row) (hr : r ∈ rows3351) : r ∈ blockRows := by
  rw [src3351] at hr
  exact chunk52608 (mem_slice rfl hr)

private theorem src3352 : rows3352 = (r052608.drop 32).take 25 := by decide +kernel
theorem actual3352 (r : LabelGraph.Row) (hr : r ∈ rows3352) : r ∈ blockRows := by
  rw [src3352] at hr
  exact chunk52608 (mem_slice rfl hr)

private theorem src3353 : rows3353 = (r052608.drop 57).take 25 := by decide +kernel
theorem actual3353 (r : LabelGraph.Row) (hr : r ∈ rows3353) : r ∈ blockRows := by
  rw [src3353] at hr
  exact chunk52608 (mem_slice rfl hr)

private theorem src3354 : rows3354 = (r052608.drop 82).take 25 := by decide +kernel
theorem actual3354 (r : LabelGraph.Row) (hr : r ∈ rows3354) : r ∈ blockRows := by
  rw [src3354] at hr
  exact chunk52608 (mem_slice rfl hr)

private theorem src3355 : rows3355 = (r052608.drop 107).take 21 ++ (r052736.drop 0).take 4 := by decide +kernel
theorem actual3355 (r : LabelGraph.Row) (hr : r ∈ rows3355) : r ∈ blockRows := by
  rw [src3355] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52608 (mem_slice rfl h)) (fun h => chunk52736 (mem_slice rfl h))

private theorem src3356 : rows3356 = (r052736.drop 4).take 25 := by decide +kernel
theorem actual3356 (r : LabelGraph.Row) (hr : r ∈ rows3356) : r ∈ blockRows := by
  rw [src3356] at hr
  exact chunk52736 (mem_slice rfl hr)

private theorem src3357 : rows3357 = (r052736.drop 29).take 25 := by decide +kernel
theorem actual3357 (r : LabelGraph.Row) (hr : r ∈ rows3357) : r ∈ blockRows := by
  rw [src3357] at hr
  exact chunk52736 (mem_slice rfl hr)

theorem refl144 : ∀ r ∈ rows144, ∃ q ∈ rows3357, MirrorRow r q :=
  reflectRow_reached rows144 rows3357 (by decide +kernel)

theorem refl145 : ∀ r ∈ rows145, ∃ q ∈ rows3356, MirrorRow r q :=
  reflectRow_reached rows145 rows3356 (by decide +kernel)

theorem refl146 : ∀ r ∈ rows146, ∃ q ∈ rows3355, MirrorRow r q :=
  reflectRow_reached rows146 rows3355 (by decide +kernel)

theorem refl147 : ∀ r ∈ rows147, ∃ q ∈ rows3354, MirrorRow r q :=
  reflectRow_reached rows147 rows3354 (by decide +kernel)

theorem refl148 : ∀ r ∈ rows148, ∃ q ∈ rows3353, MirrorRow r q :=
  reflectRow_reached rows148 rows3353 (by decide +kernel)

theorem refl149 : ∀ r ∈ rows149, ∃ q ∈ rows3352, MirrorRow r q :=
  reflectRow_reached rows149 rows3352 (by decide +kernel)

theorem refl150 : ∀ r ∈ rows150, ∃ q ∈ rows3351, MirrorRow r q :=
  reflectRow_reached rows150 rows3351 (by decide +kernel)

theorem refl151 : ∀ r ∈ rows151, ∃ q ∈ rows3350, MirrorRow r q :=
  reflectRow_reached rows151 rows3350 (by decide +kernel)

theorem refl152 : ∀ r ∈ rows152, ∃ q ∈ rows3349, MirrorRow r q :=
  reflectRow_reached rows152 rows3349 (by decide +kernel)

theorem refl153 : ∀ r ∈ rows153, ∃ q ∈ rows3348, MirrorRow r q :=
  reflectRow_reached rows153 rows3348 (by decide +kernel)

theorem refl154 : ∀ r ∈ rows154, ∃ q ∈ rows3347, MirrorRow r q :=
  reflectRow_reached rows154 rows3347 (by decide +kernel)

theorem refl155 : ∀ r ∈ rows155, ∃ q ∈ rows3346, MirrorRow r q :=
  reflectRow_reached rows155 rows3346 (by decide +kernel)

theorem refl156 : ∀ r ∈ rows156, ∃ q ∈ rows3345, MirrorRow r q :=
  reflectRow_reached rows156 rows3345 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair144 : RangePair 144 145 :=
  onePair 144 (pair_covered ret_all_complete scope ranks144 linked (by decide +kernel) 144 22 (by decide)
    rows144 rows3357 actual144 actual3357 refl144 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check144))

private theorem pair145 : RangePair 145 146 :=
  onePair 145 (pair_covered ret_all_complete scope ranks145 linked (by decide +kernel) 145 22 (by decide)
    rows145 rows3356 actual145 actual3356 refl145 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check145))

private theorem pair146 : RangePair 146 147 :=
  onePair 146 (pair_covered ret_all_complete scope ranks146 linked (by decide +kernel) 146 22 (by decide)
    rows146 rows3355 actual146 actual3355 refl146 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check146))

private theorem pair147 : RangePair 147 148 :=
  onePair 147 (pair_covered ret_all_complete scope ranks147 linked (by decide +kernel) 147 22 (by decide)
    rows147 rows3354 actual147 actual3354 refl147 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check147))

private theorem pair148 : RangePair 148 149 :=
  onePair 148 (pair_covered ret_all_complete scope ranks148 linked (by decide +kernel) 148 22 (by decide)
    rows148 rows3353 actual148 actual3353 refl148 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check148))

private theorem pair149 : RangePair 149 150 :=
  onePair 149 (pair_covered ret_all_complete scope ranks149 linked (by decide +kernel) 149 22 (by decide)
    rows149 rows3352 actual149 actual3352 refl149 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check149))

private theorem pair150 : RangePair 150 151 :=
  onePair 150 (pair_covered ret_all_complete scope ranks150 linked (by decide +kernel) 150 22 (by decide)
    rows150 rows3351 actual150 actual3351 refl150 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check150))

private theorem pair151 : RangePair 151 152 :=
  onePair 151 (pair_covered ret_all_complete scope ranks151 linked (by decide +kernel) 151 22 (by decide)
    rows151 rows3350 actual151 actual3350 refl151 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check151))

private theorem pair152 : RangePair 152 153 :=
  onePair 152 (pair_covered ret_all_complete scope ranks152 linked (by decide +kernel) 152 22 (by decide)
    rows152 rows3349 actual152 actual3349 refl152 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check152))

private theorem pair153 : RangePair 153 154 :=
  onePair 153 (pair_covered ret_all_complete scope ranks153 linked (by decide +kernel) 153 22 (by decide)
    rows153 rows3348 actual153 actual3348 refl153 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check153))

private theorem pair154 : RangePair 154 155 :=
  onePair 154 (pair_covered ret_all_complete scope ranks154 linked (by decide +kernel) 154 22 (by decide)
    rows154 rows3347 actual154 actual3347 refl154 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check154))

private theorem pair155 : RangePair 155 156 :=
  onePair 155 (pair_covered ret_all_complete scope ranks155 linked (by decide +kernel) 155 22 (by decide)
    rows155 rows3346 actual155 actual3346 refl155 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check155))

private theorem pair156 : RangePair 156 157 :=
  onePair 156 (pair_covered ret_all_complete scope ranks156 linked (by decide +kernel) 156 22 (by decide)
    rows156 rows3345 actual156 actual3345 refl156 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check156))

theorem complete : RangePair 144 157 := 
  (joinPair (joinPair (joinPair pair144 (joinPair pair145 pair146)) (joinPair pair147 (joinPair pair148 pair149))) (joinPair (joinPair pair150 (joinPair pair151 pair152)) (joinPair (joinPair pair153 pair154) (joinPair pair155 pair156))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0144_0157
