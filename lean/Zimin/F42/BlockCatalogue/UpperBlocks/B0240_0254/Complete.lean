import Zimin.F42.BlockCatalogue.UpperBlocks.B0240_0254.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0240_0254
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk4992 {r : LabelGraph.Row} (h : r ∈ r004992) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk5120 {r : LabelGraph.Row} (h : r ∈ r005120) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk5248 {r : LabelGraph.Row} (h : r ∈ r005248) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk50432 {r : LabelGraph.Row} (h : r ∈ r050432) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50560 {r : LabelGraph.Row} (h : r ∈ r050560) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50688 {r : LabelGraph.Row} (h : r ∈ r050688) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src240 : rows240 = (r004992.drop 72).take 25 := by decide +kernel
theorem actual240 (r : LabelGraph.Row) (hr : r ∈ rows240) : r ∈ blockRows := by
  rw [src240] at hr
  exact chunk4992 (mem_slice rfl hr)

private theorem src241 : rows241 = (r004992.drop 97).take 17 := by decide +kernel
theorem actual241 (r : LabelGraph.Row) (hr : r ∈ rows241) : r ∈ blockRows := by
  rw [src241] at hr
  exact chunk4992 (mem_slice rfl hr)

private theorem src242 : rows242 = (r004992.drop 114).take 14 ++ (r005120.drop 0).take 11 := by decide +kernel
theorem actual242 (r : LabelGraph.Row) (hr : r ∈ rows242) : r ∈ blockRows := by
  rw [src242] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4992 (mem_slice rfl h)) (fun h => chunk5120 (mem_slice rfl h))

private theorem src243 : rows243 = (r005120.drop 11).take 25 := by decide +kernel
theorem actual243 (r : LabelGraph.Row) (hr : r ∈ rows243) : r ∈ blockRows := by
  rw [src243] at hr
  exact chunk5120 (mem_slice rfl hr)

private theorem src244 : rows244 = (r005120.drop 36).take 17 := by decide +kernel
theorem actual244 (r : LabelGraph.Row) (hr : r ∈ rows244) : r ∈ blockRows := by
  rw [src244] at hr
  exact chunk5120 (mem_slice rfl hr)

private theorem src245 : rows245 = (r005120.drop 53).take 25 := by decide +kernel
theorem actual245 (r : LabelGraph.Row) (hr : r ∈ rows245) : r ∈ blockRows := by
  rw [src245] at hr
  exact chunk5120 (mem_slice rfl hr)

private theorem src246 : rows246 = (r005120.drop 78).take 25 := by decide +kernel
theorem actual246 (r : LabelGraph.Row) (hr : r ∈ rows246) : r ∈ blockRows := by
  rw [src246] at hr
  exact chunk5120 (mem_slice rfl hr)

private theorem src247 : rows247 = (r005120.drop 103).take 17 := by decide +kernel
theorem actual247 (r : LabelGraph.Row) (hr : r ∈ rows247) : r ∈ blockRows := by
  rw [src247] at hr
  exact chunk5120 (mem_slice rfl hr)

private theorem src248 : rows248 = (r005120.drop 120).take 8 ++ (r005248.drop 0).take 17 := by decide +kernel
theorem actual248 (r : LabelGraph.Row) (hr : r ∈ rows248) : r ∈ blockRows := by
  rw [src248] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk5120 (mem_slice rfl h)) (fun h => chunk5248 (mem_slice rfl h))

private theorem src249 : rows249 = (r005248.drop 17).take 25 := by decide +kernel
theorem actual249 (r : LabelGraph.Row) (hr : r ∈ rows249) : r ∈ blockRows := by
  rw [src249] at hr
  exact chunk5248 (mem_slice rfl hr)

private theorem src250 : rows250 = (r005248.drop 42).take 17 := by decide +kernel
theorem actual250 (r : LabelGraph.Row) (hr : r ∈ rows250) : r ∈ blockRows := by
  rw [src250] at hr
  exact chunk5248 (mem_slice rfl hr)

private theorem src251 : rows251 = (r005248.drop 59).take 25 := by decide +kernel
theorem actual251 (r : LabelGraph.Row) (hr : r ∈ rows251) : r ∈ blockRows := by
  rw [src251] at hr
  exact chunk5248 (mem_slice rfl hr)

private theorem src252 : rows252 = (r005248.drop 84).take 25 := by decide +kernel
theorem actual252 (r : LabelGraph.Row) (hr : r ∈ rows252) : r ∈ blockRows := by
  rw [src252] at hr
  exact chunk5248 (mem_slice rfl hr)

private theorem src253 : rows253 = (r005248.drop 109).take 17 := by decide +kernel
theorem actual253 (r : LabelGraph.Row) (hr : r ∈ rows253) : r ∈ blockRows := by
  rw [src253] at hr
  exact chunk5248 (mem_slice rfl hr)

private theorem src3248 : rows3248 = (r050432.drop 8).take 17 := by decide +kernel
theorem actual3248 (r : LabelGraph.Row) (hr : r ∈ rows3248) : r ∈ blockRows := by
  rw [src3248] at hr
  exact chunk50432 (mem_slice rfl hr)

private theorem src3249 : rows3249 = (r050432.drop 25).take 25 := by decide +kernel
theorem actual3249 (r : LabelGraph.Row) (hr : r ∈ rows3249) : r ∈ blockRows := by
  rw [src3249] at hr
  exact chunk50432 (mem_slice rfl hr)

private theorem src3250 : rows3250 = (r050432.drop 50).take 25 := by decide +kernel
theorem actual3250 (r : LabelGraph.Row) (hr : r ∈ rows3250) : r ∈ blockRows := by
  rw [src3250] at hr
  exact chunk50432 (mem_slice rfl hr)

private theorem src3251 : rows3251 = (r050432.drop 75).take 17 := by decide +kernel
theorem actual3251 (r : LabelGraph.Row) (hr : r ∈ rows3251) : r ∈ blockRows := by
  rw [src3251] at hr
  exact chunk50432 (mem_slice rfl hr)

private theorem src3252 : rows3252 = (r050432.drop 92).take 25 := by decide +kernel
theorem actual3252 (r : LabelGraph.Row) (hr : r ∈ rows3252) : r ∈ blockRows := by
  rw [src3252] at hr
  exact chunk50432 (mem_slice rfl hr)

private theorem src3253 : rows3253 = (r050432.drop 117).take 11 ++ (r050560.drop 0).take 14 := by decide +kernel
theorem actual3253 (r : LabelGraph.Row) (hr : r ∈ rows3253) : r ∈ blockRows := by
  rw [src3253] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50432 (mem_slice rfl h)) (fun h => chunk50560 (mem_slice rfl h))

private theorem src3254 : rows3254 = (r050560.drop 14).take 17 := by decide +kernel
theorem actual3254 (r : LabelGraph.Row) (hr : r ∈ rows3254) : r ∈ blockRows := by
  rw [src3254] at hr
  exact chunk50560 (mem_slice rfl hr)

private theorem src3255 : rows3255 = (r050560.drop 31).take 25 := by decide +kernel
theorem actual3255 (r : LabelGraph.Row) (hr : r ∈ rows3255) : r ∈ blockRows := by
  rw [src3255] at hr
  exact chunk50560 (mem_slice rfl hr)

private theorem src3256 : rows3256 = (r050560.drop 56).take 25 := by decide +kernel
theorem actual3256 (r : LabelGraph.Row) (hr : r ∈ rows3256) : r ∈ blockRows := by
  rw [src3256] at hr
  exact chunk50560 (mem_slice rfl hr)

private theorem src3257 : rows3257 = (r050560.drop 81).take 17 := by decide +kernel
theorem actual3257 (r : LabelGraph.Row) (hr : r ∈ rows3257) : r ∈ blockRows := by
  rw [src3257] at hr
  exact chunk50560 (mem_slice rfl hr)

private theorem src3258 : rows3258 = (r050560.drop 98).take 25 := by decide +kernel
theorem actual3258 (r : LabelGraph.Row) (hr : r ∈ rows3258) : r ∈ blockRows := by
  rw [src3258] at hr
  exact chunk50560 (mem_slice rfl hr)

private theorem src3259 : rows3259 = (r050560.drop 123).take 5 ++ (r050688.drop 0).take 20 := by decide +kernel
theorem actual3259 (r : LabelGraph.Row) (hr : r ∈ rows3259) : r ∈ blockRows := by
  rw [src3259] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50560 (mem_slice rfl h)) (fun h => chunk50688 (mem_slice rfl h))

private theorem src3260 : rows3260 = (r050688.drop 20).take 17 := by decide +kernel
theorem actual3260 (r : LabelGraph.Row) (hr : r ∈ rows3260) : r ∈ blockRows := by
  rw [src3260] at hr
  exact chunk50688 (mem_slice rfl hr)

private theorem src3261 : rows3261 = (r050688.drop 37).take 25 := by decide +kernel
theorem actual3261 (r : LabelGraph.Row) (hr : r ∈ rows3261) : r ∈ blockRows := by
  rw [src3261] at hr
  exact chunk50688 (mem_slice rfl hr)

theorem refl240 : ∀ r ∈ rows240, ∃ q ∈ rows3261, MirrorRow r q :=
  reflectRow_reached rows240 rows3261 (by decide +kernel)

theorem refl241 : ∀ r ∈ rows241, ∃ q ∈ rows3260, MirrorRow r q :=
  reflectRow_reached rows241 rows3260 (by decide +kernel)

theorem refl242 : ∀ r ∈ rows242, ∃ q ∈ rows3259, MirrorRow r q :=
  reflectRow_reached rows242 rows3259 (by decide +kernel)

theorem refl243 : ∀ r ∈ rows243, ∃ q ∈ rows3258, MirrorRow r q :=
  reflectRow_reached rows243 rows3258 (by decide +kernel)

theorem refl244 : ∀ r ∈ rows244, ∃ q ∈ rows3257, MirrorRow r q :=
  reflectRow_reached rows244 rows3257 (by decide +kernel)

theorem refl245 : ∀ r ∈ rows245, ∃ q ∈ rows3256, MirrorRow r q :=
  reflectRow_reached rows245 rows3256 (by decide +kernel)

theorem refl246 : ∀ r ∈ rows246, ∃ q ∈ rows3255, MirrorRow r q :=
  reflectRow_reached rows246 rows3255 (by decide +kernel)

theorem refl247 : ∀ r ∈ rows247, ∃ q ∈ rows3254, MirrorRow r q :=
  reflectRow_reached rows247 rows3254 (by decide +kernel)

theorem refl248 : ∀ r ∈ rows248, ∃ q ∈ rows3253, MirrorRow r q :=
  reflectRow_reached rows248 rows3253 (by decide +kernel)

theorem refl249 : ∀ r ∈ rows249, ∃ q ∈ rows3252, MirrorRow r q :=
  reflectRow_reached rows249 rows3252 (by decide +kernel)

theorem refl250 : ∀ r ∈ rows250, ∃ q ∈ rows3251, MirrorRow r q :=
  reflectRow_reached rows250 rows3251 (by decide +kernel)

theorem refl251 : ∀ r ∈ rows251, ∃ q ∈ rows3250, MirrorRow r q :=
  reflectRow_reached rows251 rows3250 (by decide +kernel)

theorem refl252 : ∀ r ∈ rows252, ∃ q ∈ rows3249, MirrorRow r q :=
  reflectRow_reached rows252 rows3249 (by decide +kernel)

theorem refl253 : ∀ r ∈ rows253, ∃ q ∈ rows3248, MirrorRow r q :=
  reflectRow_reached rows253 rows3248 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair240 : RangePair 240 241 :=
  onePair 240 (pair_covered ret_all_complete scope ranks240 linked (by decide +kernel) 240 22 (by decide)
    rows240 rows3261 actual240 actual3261 refl240 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check240))

private theorem pair241 : RangePair 241 242 :=
  onePair 241 (pair_covered ret_all_complete scope ranks241 linked (by decide +kernel) 241 22 (by decide)
    rows241 rows3260 actual241 actual3260 refl241 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check241))

private theorem pair242 : RangePair 242 243 :=
  onePair 242 (pair_covered ret_all_complete scope ranks242 linked (by decide +kernel) 242 22 (by decide)
    rows242 rows3259 actual242 actual3259 refl242 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check242))

private theorem pair243 : RangePair 243 244 :=
  onePair 243 (pair_covered ret_all_complete scope ranks243 linked (by decide +kernel) 243 22 (by decide)
    rows243 rows3258 actual243 actual3258 refl243 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check243))

private theorem pair244 : RangePair 244 245 :=
  onePair 244 (pair_covered ret_all_complete scope ranks244 linked (by decide +kernel) 244 22 (by decide)
    rows244 rows3257 actual244 actual3257 refl244 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check244))

private theorem pair245 : RangePair 245 246 :=
  onePair 245 (pair_covered ret_all_complete scope ranks245 linked (by decide +kernel) 245 22 (by decide)
    rows245 rows3256 actual245 actual3256 refl245 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check245))

private theorem pair246 : RangePair 246 247 :=
  onePair 246 (pair_covered ret_all_complete scope ranks246 linked (by decide +kernel) 246 22 (by decide)
    rows246 rows3255 actual246 actual3255 refl246 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check246))

private theorem pair247 : RangePair 247 248 :=
  onePair 247 (pair_covered ret_all_complete scope ranks247 linked (by decide +kernel) 247 22 (by decide)
    rows247 rows3254 actual247 actual3254 refl247 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check247))

private theorem pair248 : RangePair 248 249 :=
  onePair 248 (pair_covered ret_all_complete scope ranks248 linked (by decide +kernel) 248 22 (by decide)
    rows248 rows3253 actual248 actual3253 refl248 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check248))

private theorem pair249 : RangePair 249 250 :=
  onePair 249 (pair_covered ret_all_complete scope ranks249 linked (by decide +kernel) 249 22 (by decide)
    rows249 rows3252 actual249 actual3252 refl249 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check249))

private theorem pair250 : RangePair 250 251 :=
  onePair 250 (pair_covered ret_all_complete scope ranks250 linked (by decide +kernel) 250 22 (by decide)
    rows250 rows3251 actual250 actual3251 refl250 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check250))

private theorem pair251 : RangePair 251 252 :=
  onePair 251 (pair_covered ret_all_complete scope ranks251 linked (by decide +kernel) 251 22 (by decide)
    rows251 rows3250 actual251 actual3250 refl251 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check251))

private theorem pair252 : RangePair 252 253 :=
  onePair 252 (pair_covered ret_all_complete scope ranks252 linked (by decide +kernel) 252 22 (by decide)
    rows252 rows3249 actual252 actual3249 refl252 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check252))

private theorem pair253 : RangePair 253 254 :=
  onePair 253 (pair_covered ret_all_complete scope ranks253 linked (by decide +kernel) 253 22 (by decide)
    rows253 rows3248 actual253 actual3248 refl253 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check253))

theorem complete : RangePair 240 254 := 
  (joinPair (joinPair (joinPair pair240 (joinPair pair241 pair242)) (joinPair (joinPair pair243 pair244) (joinPair pair245 pair246))) (joinPair (joinPair pair247 (joinPair pair248 pair249)) (joinPair (joinPair pair250 pair251) (joinPair pair252 pair253))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0240_0254
