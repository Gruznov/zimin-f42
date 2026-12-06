import Zimin.F42.BlockCatalogue.UpperBlocks.B0228_0240.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0228_0240
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk4736 {r : LabelGraph.Row} (h : r ∈ r004736) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk4864 {r : LabelGraph.Row} (h : r ∈ r004864) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk4992 {r : LabelGraph.Row} (h : r ∈ r004992) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk50688 {r : LabelGraph.Row} (h : r ∈ r050688) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50816 {r : LabelGraph.Row} (h : r ∈ r050816) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50944 {r : LabelGraph.Row} (h : r ∈ r050944) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src228 : rows228 = (r004736.drop 44).take 25 := by decide +kernel
theorem actual228 (r : LabelGraph.Row) (hr : r ∈ rows228) : r ∈ blockRows := by
  rw [src228] at hr
  exact chunk4736 (mem_slice rfl hr)

private theorem src229 : rows229 = (r004736.drop 69).take 25 := by decide +kernel
theorem actual229 (r : LabelGraph.Row) (hr : r ∈ rows229) : r ∈ blockRows := by
  rw [src229] at hr
  exact chunk4736 (mem_slice rfl hr)

private theorem src230 : rows230 = (r004736.drop 94).take 25 := by decide +kernel
theorem actual230 (r : LabelGraph.Row) (hr : r ∈ rows230) : r ∈ blockRows := by
  rw [src230] at hr
  exact chunk4736 (mem_slice rfl hr)

private theorem src231 : rows231 = (r004736.drop 119).take 9 ++ (r004864.drop 0).take 16 := by decide +kernel
theorem actual231 (r : LabelGraph.Row) (hr : r ∈ rows231) : r ∈ blockRows := by
  rw [src231] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4736 (mem_slice rfl h)) (fun h => chunk4864 (mem_slice rfl h))

private theorem src232 : rows232 = (r004864.drop 16).take 25 := by decide +kernel
theorem actual232 (r : LabelGraph.Row) (hr : r ∈ rows232) : r ∈ blockRows := by
  rw [src232] at hr
  exact chunk4864 (mem_slice rfl hr)

private theorem src233 : rows233 = (r004864.drop 41).take 25 := by decide +kernel
theorem actual233 (r : LabelGraph.Row) (hr : r ∈ rows233) : r ∈ blockRows := by
  rw [src233] at hr
  exact chunk4864 (mem_slice rfl hr)

private theorem src234 : rows234 = (r004864.drop 66).take 25 := by decide +kernel
theorem actual234 (r : LabelGraph.Row) (hr : r ∈ rows234) : r ∈ blockRows := by
  rw [src234] at hr
  exact chunk4864 (mem_slice rfl hr)

private theorem src235 : rows235 = (r004864.drop 91).take 17 := by decide +kernel
theorem actual235 (r : LabelGraph.Row) (hr : r ∈ rows235) : r ∈ blockRows := by
  rw [src235] at hr
  exact chunk4864 (mem_slice rfl hr)

private theorem src236 : rows236 = (r004864.drop 108).take 20 ++ (r004992.drop 0).take 5 := by decide +kernel
theorem actual236 (r : LabelGraph.Row) (hr : r ∈ rows236) : r ∈ blockRows := by
  rw [src236] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4864 (mem_slice rfl h)) (fun h => chunk4992 (mem_slice rfl h))

private theorem src237 : rows237 = (r004992.drop 5).take 25 := by decide +kernel
theorem actual237 (r : LabelGraph.Row) (hr : r ∈ rows237) : r ∈ blockRows := by
  rw [src237] at hr
  exact chunk4992 (mem_slice rfl hr)

private theorem src238 : rows238 = (r004992.drop 30).take 17 := by decide +kernel
theorem actual238 (r : LabelGraph.Row) (hr : r ∈ rows238) : r ∈ blockRows := by
  rw [src238] at hr
  exact chunk4992 (mem_slice rfl hr)

private theorem src239 : rows239 = (r004992.drop 47).take 25 := by decide +kernel
theorem actual239 (r : LabelGraph.Row) (hr : r ∈ rows239) : r ∈ blockRows := by
  rw [src239] at hr
  exact chunk4992 (mem_slice rfl hr)

private theorem src3262 : rows3262 = (r050688.drop 62).take 25 := by decide +kernel
theorem actual3262 (r : LabelGraph.Row) (hr : r ∈ rows3262) : r ∈ blockRows := by
  rw [src3262] at hr
  exact chunk50688 (mem_slice rfl hr)

private theorem src3263 : rows3263 = (r050688.drop 87).take 17 := by decide +kernel
theorem actual3263 (r : LabelGraph.Row) (hr : r ∈ rows3263) : r ∈ blockRows := by
  rw [src3263] at hr
  exact chunk50688 (mem_slice rfl hr)

private theorem src3264 : rows3264 = (r050688.drop 104).take 24 ++ (r050816.drop 0).take 1 := by decide +kernel
theorem actual3264 (r : LabelGraph.Row) (hr : r ∈ rows3264) : r ∈ blockRows := by
  rw [src3264] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50688 (mem_slice rfl h)) (fun h => chunk50816 (mem_slice rfl h))

private theorem src3265 : rows3265 = (r050816.drop 1).take 25 := by decide +kernel
theorem actual3265 (r : LabelGraph.Row) (hr : r ∈ rows3265) : r ∈ blockRows := by
  rw [src3265] at hr
  exact chunk50816 (mem_slice rfl hr)

private theorem src3266 : rows3266 = (r050816.drop 26).take 17 := by decide +kernel
theorem actual3266 (r : LabelGraph.Row) (hr : r ∈ rows3266) : r ∈ blockRows := by
  rw [src3266] at hr
  exact chunk50816 (mem_slice rfl hr)

private theorem src3267 : rows3267 = (r050816.drop 43).take 25 := by decide +kernel
theorem actual3267 (r : LabelGraph.Row) (hr : r ∈ rows3267) : r ∈ blockRows := by
  rw [src3267] at hr
  exact chunk50816 (mem_slice rfl hr)

private theorem src3268 : rows3268 = (r050816.drop 68).take 25 := by decide +kernel
theorem actual3268 (r : LabelGraph.Row) (hr : r ∈ rows3268) : r ∈ blockRows := by
  rw [src3268] at hr
  exact chunk50816 (mem_slice rfl hr)

private theorem src3269 : rows3269 = (r050816.drop 93).take 25 := by decide +kernel
theorem actual3269 (r : LabelGraph.Row) (hr : r ∈ rows3269) : r ∈ blockRows := by
  rw [src3269] at hr
  exact chunk50816 (mem_slice rfl hr)

private theorem src3270 : rows3270 = (r050816.drop 118).take 10 ++ (r050944.drop 0).take 15 := by decide +kernel
theorem actual3270 (r : LabelGraph.Row) (hr : r ∈ rows3270) : r ∈ blockRows := by
  rw [src3270] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50816 (mem_slice rfl h)) (fun h => chunk50944 (mem_slice rfl h))

private theorem src3271 : rows3271 = (r050944.drop 15).take 25 := by decide +kernel
theorem actual3271 (r : LabelGraph.Row) (hr : r ∈ rows3271) : r ∈ blockRows := by
  rw [src3271] at hr
  exact chunk50944 (mem_slice rfl hr)

private theorem src3272 : rows3272 = (r050944.drop 40).take 25 := by decide +kernel
theorem actual3272 (r : LabelGraph.Row) (hr : r ∈ rows3272) : r ∈ blockRows := by
  rw [src3272] at hr
  exact chunk50944 (mem_slice rfl hr)

private theorem src3273 : rows3273 = (r050944.drop 65).take 25 := by decide +kernel
theorem actual3273 (r : LabelGraph.Row) (hr : r ∈ rows3273) : r ∈ blockRows := by
  rw [src3273] at hr
  exact chunk50944 (mem_slice rfl hr)

theorem refl228 : ∀ r ∈ rows228, ∃ q ∈ rows3273, MirrorRow r q :=
  reflectRow_reached rows228 rows3273 (by decide +kernel)

theorem refl229 : ∀ r ∈ rows229, ∃ q ∈ rows3272, MirrorRow r q :=
  reflectRow_reached rows229 rows3272 (by decide +kernel)

theorem refl230 : ∀ r ∈ rows230, ∃ q ∈ rows3271, MirrorRow r q :=
  reflectRow_reached rows230 rows3271 (by decide +kernel)

theorem refl231 : ∀ r ∈ rows231, ∃ q ∈ rows3270, MirrorRow r q :=
  reflectRow_reached rows231 rows3270 (by decide +kernel)

theorem refl232 : ∀ r ∈ rows232, ∃ q ∈ rows3269, MirrorRow r q :=
  reflectRow_reached rows232 rows3269 (by decide +kernel)

theorem refl233 : ∀ r ∈ rows233, ∃ q ∈ rows3268, MirrorRow r q :=
  reflectRow_reached rows233 rows3268 (by decide +kernel)

theorem refl234 : ∀ r ∈ rows234, ∃ q ∈ rows3267, MirrorRow r q :=
  reflectRow_reached rows234 rows3267 (by decide +kernel)

theorem refl235 : ∀ r ∈ rows235, ∃ q ∈ rows3266, MirrorRow r q :=
  reflectRow_reached rows235 rows3266 (by decide +kernel)

theorem refl236 : ∀ r ∈ rows236, ∃ q ∈ rows3265, MirrorRow r q :=
  reflectRow_reached rows236 rows3265 (by decide +kernel)

theorem refl237 : ∀ r ∈ rows237, ∃ q ∈ rows3264, MirrorRow r q :=
  reflectRow_reached rows237 rows3264 (by decide +kernel)

theorem refl238 : ∀ r ∈ rows238, ∃ q ∈ rows3263, MirrorRow r q :=
  reflectRow_reached rows238 rows3263 (by decide +kernel)

theorem refl239 : ∀ r ∈ rows239, ∃ q ∈ rows3262, MirrorRow r q :=
  reflectRow_reached rows239 rows3262 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair228 : RangePair 228 229 :=
  onePair 228 (pair_covered ret_all_complete scope ranks228 linked (by decide +kernel) 228 22 (by decide)
    rows228 rows3273 actual228 actual3273 refl228 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check228))

private theorem pair229 : RangePair 229 230 :=
  onePair 229 (pair_covered ret_all_complete scope ranks229 linked (by decide +kernel) 229 22 (by decide)
    rows229 rows3272 actual229 actual3272 refl229 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check229))

private theorem pair230 : RangePair 230 231 :=
  onePair 230 (pair_covered ret_all_complete scope ranks230 linked (by decide +kernel) 230 22 (by decide)
    rows230 rows3271 actual230 actual3271 refl230 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check230))

private theorem pair231 : RangePair 231 232 :=
  onePair 231 (pair_covered ret_all_complete scope ranks231 linked (by decide +kernel) 231 22 (by decide)
    rows231 rows3270 actual231 actual3270 refl231 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check231))

private theorem pair232 : RangePair 232 233 :=
  onePair 232 (pair_covered ret_all_complete scope ranks232 linked (by decide +kernel) 232 22 (by decide)
    rows232 rows3269 actual232 actual3269 refl232 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check232))

private theorem pair233 : RangePair 233 234 :=
  onePair 233 (pair_covered ret_all_complete scope ranks233 linked (by decide +kernel) 233 22 (by decide)
    rows233 rows3268 actual233 actual3268 refl233 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check233))

private theorem pair234 : RangePair 234 235 :=
  onePair 234 (pair_covered ret_all_complete scope ranks234 linked (by decide +kernel) 234 22 (by decide)
    rows234 rows3267 actual234 actual3267 refl234 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check234))

private theorem pair235 : RangePair 235 236 :=
  onePair 235 (pair_covered ret_all_complete scope ranks235 linked (by decide +kernel) 235 22 (by decide)
    rows235 rows3266 actual235 actual3266 refl235 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check235))

private theorem pair236 : RangePair 236 237 :=
  onePair 236 (pair_covered ret_all_complete scope ranks236 linked (by decide +kernel) 236 22 (by decide)
    rows236 rows3265 actual236 actual3265 refl236 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check236))

private theorem pair237 : RangePair 237 238 :=
  onePair 237 (pair_covered ret_all_complete scope ranks237 linked (by decide +kernel) 237 22 (by decide)
    rows237 rows3264 actual237 actual3264 refl237 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check237))

private theorem pair238 : RangePair 238 239 :=
  onePair 238 (pair_covered ret_all_complete scope ranks238 linked (by decide +kernel) 238 22 (by decide)
    rows238 rows3263 actual238 actual3263 refl238 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check238))

private theorem pair239 : RangePair 239 240 :=
  onePair 239 (pair_covered ret_all_complete scope ranks239 linked (by decide +kernel) 239 22 (by decide)
    rows239 rows3262 actual239 actual3262 refl239 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check239))

theorem complete : RangePair 228 240 := 
  (joinPair (joinPair (joinPair pair228 (joinPair pair229 pair230)) (joinPair pair231 (joinPair pair232 pair233))) (joinPair (joinPair pair234 (joinPair pair235 pair236)) (joinPair pair237 (joinPair pair238 pair239))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0228_0240
