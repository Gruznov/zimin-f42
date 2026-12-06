import Zimin.F42.BlockCatalogue.UpperBlocks.B0271_0287.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0271_0287
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk5632 {r : LabelGraph.Row} (h : r ∈ r005632) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk5760 {r : LabelGraph.Row} (h : r ∈ r005760) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk5888 {r : LabelGraph.Row} (h : r ∈ r005888) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6016 {r : LabelGraph.Row} (h : r ∈ r006016) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk49664 {r : LabelGraph.Row} (h : r ∈ r049664) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk49792 {r : LabelGraph.Row} (h : r ∈ r049792) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk49920 {r : LabelGraph.Row} (h : r ∈ r049920) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50048 {r : LabelGraph.Row} (h : r ∈ r050048) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src271 : rows271 = (r005632.drop 95).take 17 := by decide +kernel
theorem actual271 (r : LabelGraph.Row) (hr : r ∈ rows271) : r ∈ blockRows := by
  rw [src271] at hr
  exact chunk5632 (mem_slice rfl hr)

private theorem src272 : rows272 = (r005632.drop 112).take 16 ++ (r005760.drop 0).take 1 := by decide +kernel
theorem actual272 (r : LabelGraph.Row) (hr : r ∈ rows272) : r ∈ blockRows := by
  rw [src272] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk5632 (mem_slice rfl h)) (fun h => chunk5760 (mem_slice rfl h))

private theorem src273 : rows273 = (r005760.drop 1).take 17 := by decide +kernel
theorem actual273 (r : LabelGraph.Row) (hr : r ∈ rows273) : r ∈ blockRows := by
  rw [src273] at hr
  exact chunk5760 (mem_slice rfl hr)

private theorem src274 : rows274 = (r005760.drop 18).take 25 := by decide +kernel
theorem actual274 (r : LabelGraph.Row) (hr : r ∈ rows274) : r ∈ blockRows := by
  rw [src274] at hr
  exact chunk5760 (mem_slice rfl hr)

private theorem src275 : rows275 = (r005760.drop 43).take 25 := by decide +kernel
theorem actual275 (r : LabelGraph.Row) (hr : r ∈ rows275) : r ∈ blockRows := by
  rw [src275] at hr
  exact chunk5760 (mem_slice rfl hr)

private theorem src276 : rows276 = (r005760.drop 68).take 25 := by decide +kernel
theorem actual276 (r : LabelGraph.Row) (hr : r ∈ rows276) : r ∈ blockRows := by
  rw [src276] at hr
  exact chunk5760 (mem_slice rfl hr)

private theorem src277 : rows277 = (r005760.drop 93).take 25 := by decide +kernel
theorem actual277 (r : LabelGraph.Row) (hr : r ∈ rows277) : r ∈ blockRows := by
  rw [src277] at hr
  exact chunk5760 (mem_slice rfl hr)

private theorem src278 : rows278 = (r005760.drop 118).take 10 ++ (r005888.drop 0).take 7 := by decide +kernel
theorem actual278 (r : LabelGraph.Row) (hr : r ∈ rows278) : r ∈ blockRows := by
  rw [src278] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk5760 (mem_slice rfl h)) (fun h => chunk5888 (mem_slice rfl h))

private theorem src279 : rows279 = (r005888.drop 7).take 25 := by decide +kernel
theorem actual279 (r : LabelGraph.Row) (hr : r ∈ rows279) : r ∈ blockRows := by
  rw [src279] at hr
  exact chunk5888 (mem_slice rfl hr)

private theorem src280 : rows280 = (r005888.drop 32).take 17 := by decide +kernel
theorem actual280 (r : LabelGraph.Row) (hr : r ∈ rows280) : r ∈ blockRows := by
  rw [src280] at hr
  exact chunk5888 (mem_slice rfl hr)

private theorem src281 : rows281 = (r005888.drop 49).take 17 := by decide +kernel
theorem actual281 (r : LabelGraph.Row) (hr : r ∈ rows281) : r ∈ blockRows := by
  rw [src281] at hr
  exact chunk5888 (mem_slice rfl hr)

private theorem src282 : rows282 = (r005888.drop 66).take 25 := by decide +kernel
theorem actual282 (r : LabelGraph.Row) (hr : r ∈ rows282) : r ∈ blockRows := by
  rw [src282] at hr
  exact chunk5888 (mem_slice rfl hr)

private theorem src283 : rows283 = (r005888.drop 91).take 25 := by decide +kernel
theorem actual283 (r : LabelGraph.Row) (hr : r ∈ rows283) : r ∈ blockRows := by
  rw [src283] at hr
  exact chunk5888 (mem_slice rfl hr)

private theorem src284 : rows284 = (r005888.drop 116).take 12 ++ (r006016.drop 0).take 13 := by decide +kernel
theorem actual284 (r : LabelGraph.Row) (hr : r ∈ rows284) : r ∈ blockRows := by
  rw [src284] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk5888 (mem_slice rfl h)) (fun h => chunk6016 (mem_slice rfl h))

private theorem src285 : rows285 = (r006016.drop 13).take 17 := by decide +kernel
theorem actual285 (r : LabelGraph.Row) (hr : r ∈ rows285) : r ∈ blockRows := by
  rw [src285] at hr
  exact chunk6016 (mem_slice rfl hr)

private theorem src286 : rows286 = (r006016.drop 30).take 25 := by decide +kernel
theorem actual286 (r : LabelGraph.Row) (hr : r ∈ rows286) : r ∈ blockRows := by
  rw [src286] at hr
  exact chunk6016 (mem_slice rfl hr)

private theorem src3215 : rows3215 = (r049664.drop 79).take 25 := by decide +kernel
theorem actual3215 (r : LabelGraph.Row) (hr : r ∈ rows3215) : r ∈ blockRows := by
  rw [src3215] at hr
  exact chunk49664 (mem_slice rfl hr)

private theorem src3216 : rows3216 = (r049664.drop 104).take 17 := by decide +kernel
theorem actual3216 (r : LabelGraph.Row) (hr : r ∈ rows3216) : r ∈ blockRows := by
  rw [src3216] at hr
  exact chunk49664 (mem_slice rfl hr)

private theorem src3217 : rows3217 = (r049664.drop 121).take 7 ++ (r049792.drop 0).take 18 := by decide +kernel
theorem actual3217 (r : LabelGraph.Row) (hr : r ∈ rows3217) : r ∈ blockRows := by
  rw [src3217] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk49664 (mem_slice rfl h)) (fun h => chunk49792 (mem_slice rfl h))

private theorem src3218 : rows3218 = (r049792.drop 18).take 25 := by decide +kernel
theorem actual3218 (r : LabelGraph.Row) (hr : r ∈ rows3218) : r ∈ blockRows := by
  rw [src3218] at hr
  exact chunk49792 (mem_slice rfl hr)

private theorem src3219 : rows3219 = (r049792.drop 43).take 25 := by decide +kernel
theorem actual3219 (r : LabelGraph.Row) (hr : r ∈ rows3219) : r ∈ blockRows := by
  rw [src3219] at hr
  exact chunk49792 (mem_slice rfl hr)

private theorem src3220 : rows3220 = (r049792.drop 68).take 17 := by decide +kernel
theorem actual3220 (r : LabelGraph.Row) (hr : r ∈ rows3220) : r ∈ blockRows := by
  rw [src3220] at hr
  exact chunk49792 (mem_slice rfl hr)

private theorem src3221 : rows3221 = (r049792.drop 85).take 17 := by decide +kernel
theorem actual3221 (r : LabelGraph.Row) (hr : r ∈ rows3221) : r ∈ blockRows := by
  rw [src3221] at hr
  exact chunk49792 (mem_slice rfl hr)

private theorem src3222 : rows3222 = (r049792.drop 102).take 25 := by decide +kernel
theorem actual3222 (r : LabelGraph.Row) (hr : r ∈ rows3222) : r ∈ blockRows := by
  rw [src3222] at hr
  exact chunk49792 (mem_slice rfl hr)

private theorem src3223 : rows3223 = (r049792.drop 127).take 1 ++ (r049920.drop 0).take 16 := by decide +kernel
theorem actual3223 (r : LabelGraph.Row) (hr : r ∈ rows3223) : r ∈ blockRows := by
  rw [src3223] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk49792 (mem_slice rfl h)) (fun h => chunk49920 (mem_slice rfl h))

private theorem src3224 : rows3224 = (r049920.drop 16).take 25 := by decide +kernel
theorem actual3224 (r : LabelGraph.Row) (hr : r ∈ rows3224) : r ∈ blockRows := by
  rw [src3224] at hr
  exact chunk49920 (mem_slice rfl hr)

private theorem src3225 : rows3225 = (r049920.drop 41).take 25 := by decide +kernel
theorem actual3225 (r : LabelGraph.Row) (hr : r ∈ rows3225) : r ∈ blockRows := by
  rw [src3225] at hr
  exact chunk49920 (mem_slice rfl hr)

private theorem src3226 : rows3226 = (r049920.drop 66).take 25 := by decide +kernel
theorem actual3226 (r : LabelGraph.Row) (hr : r ∈ rows3226) : r ∈ blockRows := by
  rw [src3226] at hr
  exact chunk49920 (mem_slice rfl hr)

private theorem src3227 : rows3227 = (r049920.drop 91).take 25 := by decide +kernel
theorem actual3227 (r : LabelGraph.Row) (hr : r ∈ rows3227) : r ∈ blockRows := by
  rw [src3227] at hr
  exact chunk49920 (mem_slice rfl hr)

private theorem src3228 : rows3228 = (r049920.drop 116).take 12 ++ (r050048.drop 0).take 5 := by decide +kernel
theorem actual3228 (r : LabelGraph.Row) (hr : r ∈ rows3228) : r ∈ blockRows := by
  rw [src3228] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk49920 (mem_slice rfl h)) (fun h => chunk50048 (mem_slice rfl h))

private theorem src3229 : rows3229 = (r050048.drop 5).take 17 := by decide +kernel
theorem actual3229 (r : LabelGraph.Row) (hr : r ∈ rows3229) : r ∈ blockRows := by
  rw [src3229] at hr
  exact chunk50048 (mem_slice rfl hr)

private theorem src3230 : rows3230 = (r050048.drop 22).take 17 := by decide +kernel
theorem actual3230 (r : LabelGraph.Row) (hr : r ∈ rows3230) : r ∈ blockRows := by
  rw [src3230] at hr
  exact chunk50048 (mem_slice rfl hr)

theorem refl271 : ∀ r ∈ rows271, ∃ q ∈ rows3230, MirrorRow r q :=
  reflectRow_reached rows271 rows3230 (by decide +kernel)

theorem refl272 : ∀ r ∈ rows272, ∃ q ∈ rows3229, MirrorRow r q :=
  reflectRow_reached rows272 rows3229 (by decide +kernel)

theorem refl273 : ∀ r ∈ rows273, ∃ q ∈ rows3228, MirrorRow r q :=
  reflectRow_reached rows273 rows3228 (by decide +kernel)

theorem refl274 : ∀ r ∈ rows274, ∃ q ∈ rows3227, MirrorRow r q :=
  reflectRow_reached rows274 rows3227 (by decide +kernel)

theorem refl275 : ∀ r ∈ rows275, ∃ q ∈ rows3226, MirrorRow r q :=
  reflectRow_reached rows275 rows3226 (by decide +kernel)

theorem refl276 : ∀ r ∈ rows276, ∃ q ∈ rows3225, MirrorRow r q :=
  reflectRow_reached rows276 rows3225 (by decide +kernel)

theorem refl277 : ∀ r ∈ rows277, ∃ q ∈ rows3224, MirrorRow r q :=
  reflectRow_reached rows277 rows3224 (by decide +kernel)

theorem refl278 : ∀ r ∈ rows278, ∃ q ∈ rows3223, MirrorRow r q :=
  reflectRow_reached rows278 rows3223 (by decide +kernel)

theorem refl279 : ∀ r ∈ rows279, ∃ q ∈ rows3222, MirrorRow r q :=
  reflectRow_reached rows279 rows3222 (by decide +kernel)

theorem refl280 : ∀ r ∈ rows280, ∃ q ∈ rows3221, MirrorRow r q :=
  reflectRow_reached rows280 rows3221 (by decide +kernel)

theorem refl281 : ∀ r ∈ rows281, ∃ q ∈ rows3220, MirrorRow r q :=
  reflectRow_reached rows281 rows3220 (by decide +kernel)

theorem refl282 : ∀ r ∈ rows282, ∃ q ∈ rows3219, MirrorRow r q :=
  reflectRow_reached rows282 rows3219 (by decide +kernel)

theorem refl283 : ∀ r ∈ rows283, ∃ q ∈ rows3218, MirrorRow r q :=
  reflectRow_reached rows283 rows3218 (by decide +kernel)

theorem refl284 : ∀ r ∈ rows284, ∃ q ∈ rows3217, MirrorRow r q :=
  reflectRow_reached rows284 rows3217 (by decide +kernel)

theorem refl285 : ∀ r ∈ rows285, ∃ q ∈ rows3216, MirrorRow r q :=
  reflectRow_reached rows285 rows3216 (by decide +kernel)

theorem refl286 : ∀ r ∈ rows286, ∃ q ∈ rows3215, MirrorRow r q :=
  reflectRow_reached rows286 rows3215 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair271 : RangePair 271 272 :=
  onePair 271 (pair_covered ret_all_complete scope ranks271 linked (by decide +kernel) 271 22 (by decide)
    rows271 rows3230 actual271 actual3230 refl271 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check271))

private theorem pair272 : RangePair 272 273 :=
  onePair 272 (pair_covered ret_all_complete scope ranks272 linked (by decide +kernel) 272 22 (by decide)
    rows272 rows3229 actual272 actual3229 refl272 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check272))

private theorem pair273 : RangePair 273 274 :=
  onePair 273 (pair_covered ret_all_complete scope ranks273 linked (by decide +kernel) 273 22 (by decide)
    rows273 rows3228 actual273 actual3228 refl273 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check273))

private theorem pair274 : RangePair 274 275 :=
  onePair 274 (pair_covered ret_all_complete scope ranks274 linked (by decide +kernel) 274 22 (by decide)
    rows274 rows3227 actual274 actual3227 refl274 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check274))

private theorem pair275 : RangePair 275 276 :=
  onePair 275 (pair_covered ret_all_complete scope ranks275 linked (by decide +kernel) 275 22 (by decide)
    rows275 rows3226 actual275 actual3226 refl275 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check275))

private theorem pair276 : RangePair 276 277 :=
  onePair 276 (pair_covered ret_all_complete scope ranks276 linked (by decide +kernel) 276 22 (by decide)
    rows276 rows3225 actual276 actual3225 refl276 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check276))

private theorem pair277 : RangePair 277 278 :=
  onePair 277 (pair_covered ret_all_complete scope ranks277 linked (by decide +kernel) 277 22 (by decide)
    rows277 rows3224 actual277 actual3224 refl277 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check277))

private theorem pair278 : RangePair 278 279 :=
  onePair 278 (pair_covered ret_all_complete scope ranks278 linked (by decide +kernel) 278 22 (by decide)
    rows278 rows3223 actual278 actual3223 refl278 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check278))

private theorem pair279 : RangePair 279 280 :=
  onePair 279 (pair_covered ret_all_complete scope ranks279 linked (by decide +kernel) 279 22 (by decide)
    rows279 rows3222 actual279 actual3222 refl279 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check279))

private theorem pair280 : RangePair 280 281 :=
  onePair 280 (pair_covered ret_all_complete scope ranks280 linked (by decide +kernel) 280 22 (by decide)
    rows280 rows3221 actual280 actual3221 refl280 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check280))

private theorem pair281 : RangePair 281 282 :=
  onePair 281 (pair_covered ret_all_complete scope ranks281 linked (by decide +kernel) 281 22 (by decide)
    rows281 rows3220 actual281 actual3220 refl281 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check281))

private theorem pair282 : RangePair 282 283 :=
  onePair 282 (pair_covered ret_all_complete scope ranks282 linked (by decide +kernel) 282 22 (by decide)
    rows282 rows3219 actual282 actual3219 refl282 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check282))

private theorem pair283 : RangePair 283 284 :=
  onePair 283 (pair_covered ret_all_complete scope ranks283 linked (by decide +kernel) 283 22 (by decide)
    rows283 rows3218 actual283 actual3218 refl283 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check283))

private theorem pair284 : RangePair 284 285 :=
  onePair 284 (pair_covered ret_all_complete scope ranks284 linked (by decide +kernel) 284 22 (by decide)
    rows284 rows3217 actual284 actual3217 refl284 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check284))

private theorem pair285 : RangePair 285 286 :=
  onePair 285 (pair_covered ret_all_complete scope ranks285 linked (by decide +kernel) 285 22 (by decide)
    rows285 rows3216 actual285 actual3216 refl285 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check285))

private theorem pair286 : RangePair 286 287 :=
  onePair 286 (pair_covered ret_all_complete scope ranks286 linked (by decide +kernel) 286 22 (by decide)
    rows286 rows3215 actual286 actual3215 refl286 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check286))

theorem complete : RangePair 271 287 := 
  (joinPair (joinPair (joinPair (joinPair pair271 pair272) (joinPair pair273 pair274)) (joinPair (joinPair pair275 pair276) (joinPair pair277 pair278))) (joinPair (joinPair (joinPair pair279 pair280) (joinPair pair281 pair282)) (joinPair (joinPair pair283 pair284) (joinPair pair285 pair286))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0271_0287
