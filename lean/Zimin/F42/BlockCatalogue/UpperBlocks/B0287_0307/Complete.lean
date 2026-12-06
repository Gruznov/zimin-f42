import Zimin.F42.BlockCatalogue.UpperBlocks.B0287_0307.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0287_0307
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk6016 {r : LabelGraph.Row} (h : r ∈ r006016) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6144 {r : LabelGraph.Row} (h : r ∈ r006144) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6272 {r : LabelGraph.Row} (h : r ∈ r006272) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6400 {r : LabelGraph.Row} (h : r ∈ r006400) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk49280 {r : LabelGraph.Row} (h : r ∈ r049280) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk49408 {r : LabelGraph.Row} (h : r ∈ r049408) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk49536 {r : LabelGraph.Row} (h : r ∈ r049536) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk49664 {r : LabelGraph.Row} (h : r ∈ r049664) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src287 : rows287 = (r006016.drop 55).take 25 := by decide +kernel
theorem actual287 (r : LabelGraph.Row) (hr : r ∈ rows287) : r ∈ blockRows := by
  rw [src287] at hr
  exact chunk6016 (mem_slice rfl hr)

private theorem src288 : rows288 = (r006016.drop 80).take 17 := by decide +kernel
theorem actual288 (r : LabelGraph.Row) (hr : r ∈ rows288) : r ∈ blockRows := by
  rw [src288] at hr
  exact chunk6016 (mem_slice rfl hr)

private theorem src289 : rows289 = (r006016.drop 97).take 17 := by decide +kernel
theorem actual289 (r : LabelGraph.Row) (hr : r ∈ rows289) : r ∈ blockRows := by
  rw [src289] at hr
  exact chunk6016 (mem_slice rfl hr)

private theorem src290 : rows290 = (r006016.drop 114).take 14 ++ (r006144.drop 0).take 3 := by decide +kernel
theorem actual290 (r : LabelGraph.Row) (hr : r ∈ rows290) : r ∈ blockRows := by
  rw [src290] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6016 (mem_slice rfl h)) (fun h => chunk6144 (mem_slice rfl h))

private theorem src291 : rows291 = (r006144.drop 3).take 25 := by decide +kernel
theorem actual291 (r : LabelGraph.Row) (hr : r ∈ rows291) : r ∈ blockRows := by
  rw [src291] at hr
  exact chunk6144 (mem_slice rfl hr)

private theorem src292 : rows292 = (r006144.drop 28).take 25 := by decide +kernel
theorem actual292 (r : LabelGraph.Row) (hr : r ∈ rows292) : r ∈ blockRows := by
  rw [src292] at hr
  exact chunk6144 (mem_slice rfl hr)

private theorem src293 : rows293 = (r006144.drop 53).take 17 := by decide +kernel
theorem actual293 (r : LabelGraph.Row) (hr : r ∈ rows293) : r ∈ blockRows := by
  rw [src293] at hr
  exact chunk6144 (mem_slice rfl hr)

private theorem src294 : rows294 = (r006144.drop 70).take 25 := by decide +kernel
theorem actual294 (r : LabelGraph.Row) (hr : r ∈ rows294) : r ∈ blockRows := by
  rw [src294] at hr
  exact chunk6144 (mem_slice rfl hr)

private theorem src295 : rows295 = (r006144.drop 95).take 17 := by decide +kernel
theorem actual295 (r : LabelGraph.Row) (hr : r ∈ rows295) : r ∈ blockRows := by
  rw [src295] at hr
  exact chunk6144 (mem_slice rfl hr)

private theorem src296 : rows296 = (r006144.drop 112).take 16 ++ (r006272.drop 0).take 1 := by decide +kernel
theorem actual296 (r : LabelGraph.Row) (hr : r ∈ rows296) : r ∈ blockRows := by
  rw [src296] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6144 (mem_slice rfl h)) (fun h => chunk6272 (mem_slice rfl h))

private theorem src297 : rows297 = (r006272.drop 1).take 17 := by decide +kernel
theorem actual297 (r : LabelGraph.Row) (hr : r ∈ rows297) : r ∈ blockRows := by
  rw [src297] at hr
  exact chunk6272 (mem_slice rfl hr)

private theorem src298 : rows298 = (r006272.drop 18).take 25 := by decide +kernel
theorem actual298 (r : LabelGraph.Row) (hr : r ∈ rows298) : r ∈ blockRows := by
  rw [src298] at hr
  exact chunk6272 (mem_slice rfl hr)

private theorem src299 : rows299 = (r006272.drop 43).take 25 := by decide +kernel
theorem actual299 (r : LabelGraph.Row) (hr : r ∈ rows299) : r ∈ blockRows := by
  rw [src299] at hr
  exact chunk6272 (mem_slice rfl hr)

private theorem src300 : rows300 = (r006272.drop 68).take 9 := by decide +kernel
theorem actual300 (r : LabelGraph.Row) (hr : r ∈ rows300) : r ∈ blockRows := by
  rw [src300] at hr
  exact chunk6272 (mem_slice rfl hr)

private theorem src301 : rows301 = (r006272.drop 77).take 17 := by decide +kernel
theorem actual301 (r : LabelGraph.Row) (hr : r ∈ rows301) : r ∈ blockRows := by
  rw [src301] at hr
  exact chunk6272 (mem_slice rfl hr)

private theorem src302 : rows302 = (r006272.drop 94).take 17 := by decide +kernel
theorem actual302 (r : LabelGraph.Row) (hr : r ∈ rows302) : r ∈ blockRows := by
  rw [src302] at hr
  exact chunk6272 (mem_slice rfl hr)

private theorem src303 : rows303 = (r006272.drop 111).take 17 ++ (r006400.drop 0).take 8 := by decide +kernel
theorem actual303 (r : LabelGraph.Row) (hr : r ∈ rows303) : r ∈ blockRows := by
  rw [src303] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6272 (mem_slice rfl h)) (fun h => chunk6400 (mem_slice rfl h))

private theorem src304 : rows304 = (r006400.drop 8).take 25 := by decide +kernel
theorem actual304 (r : LabelGraph.Row) (hr : r ∈ rows304) : r ∈ blockRows := by
  rw [src304] at hr
  exact chunk6400 (mem_slice rfl hr)

private theorem src305 : rows305 = (r006400.drop 33).take 17 := by decide +kernel
theorem actual305 (r : LabelGraph.Row) (hr : r ∈ rows305) : r ∈ blockRows := by
  rw [src305] at hr
  exact chunk6400 (mem_slice rfl hr)

private theorem src306 : rows306 = (r006400.drop 50).take 17 := by decide +kernel
theorem actual306 (r : LabelGraph.Row) (hr : r ∈ rows306) : r ∈ blockRows := by
  rw [src306] at hr
  exact chunk6400 (mem_slice rfl hr)

private theorem src3195 : rows3195 = (r049280.drop 67).take 17 := by decide +kernel
theorem actual3195 (r : LabelGraph.Row) (hr : r ∈ rows3195) : r ∈ blockRows := by
  rw [src3195] at hr
  exact chunk49280 (mem_slice rfl hr)

private theorem src3196 : rows3196 = (r049280.drop 84).take 17 := by decide +kernel
theorem actual3196 (r : LabelGraph.Row) (hr : r ∈ rows3196) : r ∈ blockRows := by
  rw [src3196] at hr
  exact chunk49280 (mem_slice rfl hr)

private theorem src3197 : rows3197 = (r049280.drop 101).take 25 := by decide +kernel
theorem actual3197 (r : LabelGraph.Row) (hr : r ∈ rows3197) : r ∈ blockRows := by
  rw [src3197] at hr
  exact chunk49280 (mem_slice rfl hr)

private theorem src3198 : rows3198 = (r049280.drop 126).take 2 ++ (r049408.drop 0).take 23 := by decide +kernel
theorem actual3198 (r : LabelGraph.Row) (hr : r ∈ rows3198) : r ∈ blockRows := by
  rw [src3198] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk49280 (mem_slice rfl h)) (fun h => chunk49408 (mem_slice rfl h))

private theorem src3199 : rows3199 = (r049408.drop 23).take 17 := by decide +kernel
theorem actual3199 (r : LabelGraph.Row) (hr : r ∈ rows3199) : r ∈ blockRows := by
  rw [src3199] at hr
  exact chunk49408 (mem_slice rfl hr)

private theorem src3200 : rows3200 = (r049408.drop 40).take 17 := by decide +kernel
theorem actual3200 (r : LabelGraph.Row) (hr : r ∈ rows3200) : r ∈ blockRows := by
  rw [src3200] at hr
  exact chunk49408 (mem_slice rfl hr)

private theorem src3201 : rows3201 = (r049408.drop 57).take 9 := by decide +kernel
theorem actual3201 (r : LabelGraph.Row) (hr : r ∈ rows3201) : r ∈ blockRows := by
  rw [src3201] at hr
  exact chunk49408 (mem_slice rfl hr)

private theorem src3202 : rows3202 = (r049408.drop 66).take 25 := by decide +kernel
theorem actual3202 (r : LabelGraph.Row) (hr : r ∈ rows3202) : r ∈ blockRows := by
  rw [src3202] at hr
  exact chunk49408 (mem_slice rfl hr)

private theorem src3203 : rows3203 = (r049408.drop 91).take 25 := by decide +kernel
theorem actual3203 (r : LabelGraph.Row) (hr : r ∈ rows3203) : r ∈ blockRows := by
  rw [src3203] at hr
  exact chunk49408 (mem_slice rfl hr)

private theorem src3204 : rows3204 = (r049408.drop 116).take 12 ++ (r049536.drop 0).take 5 := by decide +kernel
theorem actual3204 (r : LabelGraph.Row) (hr : r ∈ rows3204) : r ∈ blockRows := by
  rw [src3204] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk49408 (mem_slice rfl h)) (fun h => chunk49536 (mem_slice rfl h))

private theorem src3205 : rows3205 = (r049536.drop 5).take 17 := by decide +kernel
theorem actual3205 (r : LabelGraph.Row) (hr : r ∈ rows3205) : r ∈ blockRows := by
  rw [src3205] at hr
  exact chunk49536 (mem_slice rfl hr)

private theorem src3206 : rows3206 = (r049536.drop 22).take 17 := by decide +kernel
theorem actual3206 (r : LabelGraph.Row) (hr : r ∈ rows3206) : r ∈ blockRows := by
  rw [src3206] at hr
  exact chunk49536 (mem_slice rfl hr)

private theorem src3207 : rows3207 = (r049536.drop 39).take 25 := by decide +kernel
theorem actual3207 (r : LabelGraph.Row) (hr : r ∈ rows3207) : r ∈ blockRows := by
  rw [src3207] at hr
  exact chunk49536 (mem_slice rfl hr)

private theorem src3208 : rows3208 = (r049536.drop 64).take 17 := by decide +kernel
theorem actual3208 (r : LabelGraph.Row) (hr : r ∈ rows3208) : r ∈ blockRows := by
  rw [src3208] at hr
  exact chunk49536 (mem_slice rfl hr)

private theorem src3209 : rows3209 = (r049536.drop 81).take 25 := by decide +kernel
theorem actual3209 (r : LabelGraph.Row) (hr : r ∈ rows3209) : r ∈ blockRows := by
  rw [src3209] at hr
  exact chunk49536 (mem_slice rfl hr)

private theorem src3210 : rows3210 = (r049536.drop 106).take 22 ++ (r049664.drop 0).take 3 := by decide +kernel
theorem actual3210 (r : LabelGraph.Row) (hr : r ∈ rows3210) : r ∈ blockRows := by
  rw [src3210] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk49536 (mem_slice rfl h)) (fun h => chunk49664 (mem_slice rfl h))

private theorem src3211 : rows3211 = (r049664.drop 3).take 17 := by decide +kernel
theorem actual3211 (r : LabelGraph.Row) (hr : r ∈ rows3211) : r ∈ blockRows := by
  rw [src3211] at hr
  exact chunk49664 (mem_slice rfl hr)

private theorem src3212 : rows3212 = (r049664.drop 20).take 17 := by decide +kernel
theorem actual3212 (r : LabelGraph.Row) (hr : r ∈ rows3212) : r ∈ blockRows := by
  rw [src3212] at hr
  exact chunk49664 (mem_slice rfl hr)

private theorem src3213 : rows3213 = (r049664.drop 37).take 17 := by decide +kernel
theorem actual3213 (r : LabelGraph.Row) (hr : r ∈ rows3213) : r ∈ blockRows := by
  rw [src3213] at hr
  exact chunk49664 (mem_slice rfl hr)

private theorem src3214 : rows3214 = (r049664.drop 54).take 25 := by decide +kernel
theorem actual3214 (r : LabelGraph.Row) (hr : r ∈ rows3214) : r ∈ blockRows := by
  rw [src3214] at hr
  exact chunk49664 (mem_slice rfl hr)

theorem refl287 : ∀ r ∈ rows287, ∃ q ∈ rows3214, MirrorRow r q :=
  reflectRow_reached rows287 rows3214 (by decide +kernel)

theorem refl288 : ∀ r ∈ rows288, ∃ q ∈ rows3213, MirrorRow r q :=
  reflectRow_reached rows288 rows3213 (by decide +kernel)

theorem refl289 : ∀ r ∈ rows289, ∃ q ∈ rows3212, MirrorRow r q :=
  reflectRow_reached rows289 rows3212 (by decide +kernel)

theorem refl290 : ∀ r ∈ rows290, ∃ q ∈ rows3211, MirrorRow r q :=
  reflectRow_reached rows290 rows3211 (by decide +kernel)

theorem refl291 : ∀ r ∈ rows291, ∃ q ∈ rows3210, MirrorRow r q :=
  reflectRow_reached rows291 rows3210 (by decide +kernel)

theorem refl292 : ∀ r ∈ rows292, ∃ q ∈ rows3209, MirrorRow r q :=
  reflectRow_reached rows292 rows3209 (by decide +kernel)

theorem refl293 : ∀ r ∈ rows293, ∃ q ∈ rows3208, MirrorRow r q :=
  reflectRow_reached rows293 rows3208 (by decide +kernel)

theorem refl294 : ∀ r ∈ rows294, ∃ q ∈ rows3207, MirrorRow r q :=
  reflectRow_reached rows294 rows3207 (by decide +kernel)

theorem refl295 : ∀ r ∈ rows295, ∃ q ∈ rows3206, MirrorRow r q :=
  reflectRow_reached rows295 rows3206 (by decide +kernel)

theorem refl296 : ∀ r ∈ rows296, ∃ q ∈ rows3205, MirrorRow r q :=
  reflectRow_reached rows296 rows3205 (by decide +kernel)

theorem refl297 : ∀ r ∈ rows297, ∃ q ∈ rows3204, MirrorRow r q :=
  reflectRow_reached rows297 rows3204 (by decide +kernel)

theorem refl298 : ∀ r ∈ rows298, ∃ q ∈ rows3203, MirrorRow r q :=
  reflectRow_reached rows298 rows3203 (by decide +kernel)

theorem refl299 : ∀ r ∈ rows299, ∃ q ∈ rows3202, MirrorRow r q :=
  reflectRow_reached rows299 rows3202 (by decide +kernel)

theorem refl300 : ∀ r ∈ rows300, ∃ q ∈ rows3201, MirrorRow r q :=
  reflectRow_reached rows300 rows3201 (by decide +kernel)

theorem refl301 : ∀ r ∈ rows301, ∃ q ∈ rows3200, MirrorRow r q :=
  reflectRow_reached rows301 rows3200 (by decide +kernel)

theorem refl302 : ∀ r ∈ rows302, ∃ q ∈ rows3199, MirrorRow r q :=
  reflectRow_reached rows302 rows3199 (by decide +kernel)

theorem refl303 : ∀ r ∈ rows303, ∃ q ∈ rows3198, MirrorRow r q :=
  reflectRow_reached rows303 rows3198 (by decide +kernel)

theorem refl304 : ∀ r ∈ rows304, ∃ q ∈ rows3197, MirrorRow r q :=
  reflectRow_reached rows304 rows3197 (by decide +kernel)

theorem refl305 : ∀ r ∈ rows305, ∃ q ∈ rows3196, MirrorRow r q :=
  reflectRow_reached rows305 rows3196 (by decide +kernel)

theorem refl306 : ∀ r ∈ rows306, ∃ q ∈ rows3195, MirrorRow r q :=
  reflectRow_reached rows306 rows3195 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair287 : RangePair 287 288 :=
  onePair 287 (pair_covered ret_all_complete scope ranks287 linked (by decide +kernel) 287 22 (by decide)
    rows287 rows3214 actual287 actual3214 refl287 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check287))

private theorem pair288 : RangePair 288 289 :=
  onePair 288 (pair_covered ret_all_complete scope ranks288 linked (by decide +kernel) 288 22 (by decide)
    rows288 rows3213 actual288 actual3213 refl288 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check288))

private theorem pair289 : RangePair 289 290 :=
  onePair 289 (pair_covered ret_all_complete scope ranks289 linked (by decide +kernel) 289 22 (by decide)
    rows289 rows3212 actual289 actual3212 refl289 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check289))

private theorem pair290 : RangePair 290 291 :=
  onePair 290 (pair_covered ret_all_complete scope ranks290 linked (by decide +kernel) 290 22 (by decide)
    rows290 rows3211 actual290 actual3211 refl290 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check290))

private theorem pair291 : RangePair 291 292 :=
  onePair 291 (pair_covered ret_all_complete scope ranks291 linked (by decide +kernel) 291 22 (by decide)
    rows291 rows3210 actual291 actual3210 refl291 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check291))

private theorem pair292 : RangePair 292 293 :=
  onePair 292 (pair_covered ret_all_complete scope ranks292 linked (by decide +kernel) 292 22 (by decide)
    rows292 rows3209 actual292 actual3209 refl292 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check292))

private theorem pair293 : RangePair 293 294 :=
  onePair 293 (pair_covered ret_all_complete scope ranks293 linked (by decide +kernel) 293 22 (by decide)
    rows293 rows3208 actual293 actual3208 refl293 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check293))

private theorem pair294 : RangePair 294 295 :=
  onePair 294 (pair_covered ret_all_complete scope ranks294 linked (by decide +kernel) 294 22 (by decide)
    rows294 rows3207 actual294 actual3207 refl294 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check294))

private theorem pair295 : RangePair 295 296 :=
  onePair 295 (pair_covered ret_all_complete scope ranks295 linked (by decide +kernel) 295 22 (by decide)
    rows295 rows3206 actual295 actual3206 refl295 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check295))

private theorem pair296 : RangePair 296 297 :=
  onePair 296 (pair_covered ret_all_complete scope ranks296 linked (by decide +kernel) 296 22 (by decide)
    rows296 rows3205 actual296 actual3205 refl296 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check296))

private theorem pair297 : RangePair 297 298 :=
  onePair 297 (pair_covered ret_all_complete scope ranks297 linked (by decide +kernel) 297 22 (by decide)
    rows297 rows3204 actual297 actual3204 refl297 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check297))

private theorem pair298 : RangePair 298 299 :=
  onePair 298 (pair_covered ret_all_complete scope ranks298 linked (by decide +kernel) 298 22 (by decide)
    rows298 rows3203 actual298 actual3203 refl298 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check298))

private theorem pair299 : RangePair 299 300 :=
  onePair 299 (pair_covered ret_all_complete scope ranks299 linked (by decide +kernel) 299 22 (by decide)
    rows299 rows3202 actual299 actual3202 refl299 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check299))

private theorem pair300 : RangePair 300 301 :=
  onePair 300 (pair_covered ret_all_complete scope ranks300 linked (by decide +kernel) 300 22 (by decide)
    rows300 rows3201 actual300 actual3201 refl300 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check300))

private theorem pair301 : RangePair 301 302 :=
  onePair 301 (pair_covered ret_all_complete scope ranks301 linked (by decide +kernel) 301 22 (by decide)
    rows301 rows3200 actual301 actual3200 refl301 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check301))

private theorem pair302 : RangePair 302 303 :=
  onePair 302 (pair_covered ret_all_complete scope ranks302 linked (by decide +kernel) 302 22 (by decide)
    rows302 rows3199 actual302 actual3199 refl302 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check302))

private theorem pair303 : RangePair 303 304 :=
  onePair 303 (pair_covered ret_all_complete scope ranks303 linked (by decide +kernel) 303 22 (by decide)
    rows303 rows3198 actual303 actual3198 refl303 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check303))

private theorem pair304 : RangePair 304 305 :=
  onePair 304 (pair_covered ret_all_complete scope ranks304 linked (by decide +kernel) 304 22 (by decide)
    rows304 rows3197 actual304 actual3197 refl304 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check304))

private theorem pair305 : RangePair 305 306 :=
  onePair 305 (pair_covered ret_all_complete scope ranks305 linked (by decide +kernel) 305 22 (by decide)
    rows305 rows3196 actual305 actual3196 refl305 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check305))

private theorem pair306 : RangePair 306 307 :=
  onePair 306 (pair_covered ret_all_complete scope ranks306 linked (by decide +kernel) 306 22 (by decide)
    rows306 rows3195 actual306 actual3195 refl306 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check306))

theorem complete : RangePair 287 307 := 
  (joinPair (joinPair (joinPair (joinPair pair287 pair288) (joinPair pair289 (joinPair pair290 pair291))) (joinPair (joinPair pair292 pair293) (joinPair pair294 (joinPair pair295 pair296)))) (joinPair (joinPair (joinPair pair297 pair298) (joinPair pair299 (joinPair pair300 pair301))) (joinPair (joinPair pair302 pair303) (joinPair pair304 (joinPair pair305 pair306)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0287_0307
