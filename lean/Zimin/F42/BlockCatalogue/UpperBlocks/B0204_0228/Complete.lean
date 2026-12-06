import Zimin.F42.BlockCatalogue.UpperBlocks.B0204_0228.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0204_0228
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk4224 {r : LabelGraph.Row} (h : r ∈ r004224) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk4352 {r : LabelGraph.Row} (h : r ∈ r004352) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk4480 {r : LabelGraph.Row} (h : r ∈ r004480) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk4608 {r : LabelGraph.Row} (h : r ∈ r004608) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk4736 {r : LabelGraph.Row} (h : r ∈ r004736) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk50944 {r : LabelGraph.Row} (h : r ∈ r050944) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51072 {r : LabelGraph.Row} (h : r ∈ r051072) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51200 {r : LabelGraph.Row} (h : r ∈ r051200) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51328 {r : LabelGraph.Row} (h : r ∈ r051328) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51456 {r : LabelGraph.Row} (h : r ∈ r051456) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src204 : rows204 = (r004224.drop 108).take 20 ++ (r004352.drop 0).take 5 := by decide +kernel
theorem actual204 (r : LabelGraph.Row) (hr : r ∈ rows204) : r ∈ blockRows := by
  rw [src204] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4224 (mem_slice rfl h)) (fun h => chunk4352 (mem_slice rfl h))

private theorem src205 : rows205 = (r004352.drop 5).take 17 := by decide +kernel
theorem actual205 (r : LabelGraph.Row) (hr : r ∈ rows205) : r ∈ blockRows := by
  rw [src205] at hr
  exact chunk4352 (mem_slice rfl hr)

private theorem src206 : rows206 = (r004352.drop 22).take 25 := by decide +kernel
theorem actual206 (r : LabelGraph.Row) (hr : r ∈ rows206) : r ∈ blockRows := by
  rw [src206] at hr
  exact chunk4352 (mem_slice rfl hr)

private theorem src207 : rows207 = (r004352.drop 47).take 25 := by decide +kernel
theorem actual207 (r : LabelGraph.Row) (hr : r ∈ rows207) : r ∈ blockRows := by
  rw [src207] at hr
  exact chunk4352 (mem_slice rfl hr)

private theorem src208 : rows208 = (r004352.drop 72).take 25 := by decide +kernel
theorem actual208 (r : LabelGraph.Row) (hr : r ∈ rows208) : r ∈ blockRows := by
  rw [src208] at hr
  exact chunk4352 (mem_slice rfl hr)

private theorem src209 : rows209 = (r004352.drop 97).take 25 := by decide +kernel
theorem actual209 (r : LabelGraph.Row) (hr : r ∈ rows209) : r ∈ blockRows := by
  rw [src209] at hr
  exact chunk4352 (mem_slice rfl hr)

private theorem src210 : rows210 = (r004352.drop 122).take 6 ++ (r004480.drop 0).take 11 := by decide +kernel
theorem actual210 (r : LabelGraph.Row) (hr : r ∈ rows210) : r ∈ blockRows := by
  rw [src210] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4352 (mem_slice rfl h)) (fun h => chunk4480 (mem_slice rfl h))

private theorem src211 : rows211 = (r004480.drop 11).take 17 := by decide +kernel
theorem actual211 (r : LabelGraph.Row) (hr : r ∈ rows211) : r ∈ blockRows := by
  rw [src211] at hr
  exact chunk4480 (mem_slice rfl hr)

private theorem src212 : rows212 = (r004480.drop 28).take 17 := by decide +kernel
theorem actual212 (r : LabelGraph.Row) (hr : r ∈ rows212) : r ∈ blockRows := by
  rw [src212] at hr
  exact chunk4480 (mem_slice rfl hr)

private theorem src213 : rows213 = (r004480.drop 45).take 17 := by decide +kernel
theorem actual213 (r : LabelGraph.Row) (hr : r ∈ rows213) : r ∈ blockRows := by
  rw [src213] at hr
  exact chunk4480 (mem_slice rfl hr)

private theorem src214 : rows214 = (r004480.drop 62).take 9 := by decide +kernel
theorem actual214 (r : LabelGraph.Row) (hr : r ∈ rows214) : r ∈ blockRows := by
  rw [src214] at hr
  exact chunk4480 (mem_slice rfl hr)

private theorem src215 : rows215 = (r004480.drop 71).take 17 := by decide +kernel
theorem actual215 (r : LabelGraph.Row) (hr : r ∈ rows215) : r ∈ blockRows := by
  rw [src215] at hr
  exact chunk4480 (mem_slice rfl hr)

private theorem src216 : rows216 = (r004480.drop 88).take 17 := by decide +kernel
theorem actual216 (r : LabelGraph.Row) (hr : r ∈ rows216) : r ∈ blockRows := by
  rw [src216] at hr
  exact chunk4480 (mem_slice rfl hr)

private theorem src217 : rows217 = (r004480.drop 105).take 17 := by decide +kernel
theorem actual217 (r : LabelGraph.Row) (hr : r ∈ rows217) : r ∈ blockRows := by
  rw [src217] at hr
  exact chunk4480 (mem_slice rfl hr)

private theorem src218 : rows218 = (r004480.drop 122).take 6 ++ (r004608.drop 0).take 11 := by decide +kernel
theorem actual218 (r : LabelGraph.Row) (hr : r ∈ rows218) : r ∈ blockRows := by
  rw [src218] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4480 (mem_slice rfl h)) (fun h => chunk4608 (mem_slice rfl h))

private theorem src219 : rows219 = (r004608.drop 11).take 17 := by decide +kernel
theorem actual219 (r : LabelGraph.Row) (hr : r ∈ rows219) : r ∈ blockRows := by
  rw [src219] at hr
  exact chunk4608 (mem_slice rfl hr)

private theorem src220 : rows220 = (r004608.drop 28).take 17 := by decide +kernel
theorem actual220 (r : LabelGraph.Row) (hr : r ∈ rows220) : r ∈ blockRows := by
  rw [src220] at hr
  exact chunk4608 (mem_slice rfl hr)

private theorem src221 : rows221 = (r004608.drop 45).take 17 := by decide +kernel
theorem actual221 (r : LabelGraph.Row) (hr : r ∈ rows221) : r ∈ blockRows := by
  rw [src221] at hr
  exact chunk4608 (mem_slice rfl hr)

private theorem src222 : rows222 = (r004608.drop 62).take 17 := by decide +kernel
theorem actual222 (r : LabelGraph.Row) (hr : r ∈ rows222) : r ∈ blockRows := by
  rw [src222] at hr
  exact chunk4608 (mem_slice rfl hr)

private theorem src223 : rows223 = (r004608.drop 79).take 17 := by decide +kernel
theorem actual223 (r : LabelGraph.Row) (hr : r ∈ rows223) : r ∈ blockRows := by
  rw [src223] at hr
  exact chunk4608 (mem_slice rfl hr)

private theorem src224 : rows224 = (r004608.drop 96).take 17 := by decide +kernel
theorem actual224 (r : LabelGraph.Row) (hr : r ∈ rows224) : r ∈ blockRows := by
  rw [src224] at hr
  exact chunk4608 (mem_slice rfl hr)

private theorem src225 : rows225 = (r004608.drop 113).take 15 ++ (r004736.drop 0).take 2 := by decide +kernel
theorem actual225 (r : LabelGraph.Row) (hr : r ∈ rows225) : r ∈ blockRows := by
  rw [src225] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4608 (mem_slice rfl h)) (fun h => chunk4736 (mem_slice rfl h))

private theorem src226 : rows226 = (r004736.drop 2).take 17 := by decide +kernel
theorem actual226 (r : LabelGraph.Row) (hr : r ∈ rows226) : r ∈ blockRows := by
  rw [src226] at hr
  exact chunk4736 (mem_slice rfl hr)

private theorem src227 : rows227 = (r004736.drop 19).take 25 := by decide +kernel
theorem actual227 (r : LabelGraph.Row) (hr : r ∈ rows227) : r ∈ blockRows := by
  rw [src227] at hr
  exact chunk4736 (mem_slice rfl hr)

private theorem src3274 : rows3274 = (r050944.drop 90).take 25 := by decide +kernel
theorem actual3274 (r : LabelGraph.Row) (hr : r ∈ rows3274) : r ∈ blockRows := by
  rw [src3274] at hr
  exact chunk50944 (mem_slice rfl hr)

private theorem src3275 : rows3275 = (r050944.drop 115).take 13 ++ (r051072.drop 0).take 4 := by decide +kernel
theorem actual3275 (r : LabelGraph.Row) (hr : r ∈ rows3275) : r ∈ blockRows := by
  rw [src3275] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50944 (mem_slice rfl h)) (fun h => chunk51072 (mem_slice rfl h))

private theorem src3276 : rows3276 = (r051072.drop 4).take 17 := by decide +kernel
theorem actual3276 (r : LabelGraph.Row) (hr : r ∈ rows3276) : r ∈ blockRows := by
  rw [src3276] at hr
  exact chunk51072 (mem_slice rfl hr)

private theorem src3277 : rows3277 = (r051072.drop 21).take 17 := by decide +kernel
theorem actual3277 (r : LabelGraph.Row) (hr : r ∈ rows3277) : r ∈ blockRows := by
  rw [src3277] at hr
  exact chunk51072 (mem_slice rfl hr)

private theorem src3278 : rows3278 = (r051072.drop 38).take 17 := by decide +kernel
theorem actual3278 (r : LabelGraph.Row) (hr : r ∈ rows3278) : r ∈ blockRows := by
  rw [src3278] at hr
  exact chunk51072 (mem_slice rfl hr)

private theorem src3279 : rows3279 = (r051072.drop 55).take 17 := by decide +kernel
theorem actual3279 (r : LabelGraph.Row) (hr : r ∈ rows3279) : r ∈ blockRows := by
  rw [src3279] at hr
  exact chunk51072 (mem_slice rfl hr)

private theorem src3280 : rows3280 = (r051072.drop 72).take 17 := by decide +kernel
theorem actual3280 (r : LabelGraph.Row) (hr : r ∈ rows3280) : r ∈ blockRows := by
  rw [src3280] at hr
  exact chunk51072 (mem_slice rfl hr)

private theorem src3281 : rows3281 = (r051072.drop 89).take 17 := by decide +kernel
theorem actual3281 (r : LabelGraph.Row) (hr : r ∈ rows3281) : r ∈ blockRows := by
  rw [src3281] at hr
  exact chunk51072 (mem_slice rfl hr)

private theorem src3282 : rows3282 = (r051072.drop 106).take 17 := by decide +kernel
theorem actual3282 (r : LabelGraph.Row) (hr : r ∈ rows3282) : r ∈ blockRows := by
  rw [src3282] at hr
  exact chunk51072 (mem_slice rfl hr)

private theorem src3283 : rows3283 = (r051072.drop 123).take 5 ++ (r051200.drop 0).take 12 := by decide +kernel
theorem actual3283 (r : LabelGraph.Row) (hr : r ∈ rows3283) : r ∈ blockRows := by
  rw [src3283] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51072 (mem_slice rfl h)) (fun h => chunk51200 (mem_slice rfl h))

private theorem src3284 : rows3284 = (r051200.drop 12).take 17 := by decide +kernel
theorem actual3284 (r : LabelGraph.Row) (hr : r ∈ rows3284) : r ∈ blockRows := by
  rw [src3284] at hr
  exact chunk51200 (mem_slice rfl hr)

private theorem src3285 : rows3285 = (r051200.drop 29).take 17 := by decide +kernel
theorem actual3285 (r : LabelGraph.Row) (hr : r ∈ rows3285) : r ∈ blockRows := by
  rw [src3285] at hr
  exact chunk51200 (mem_slice rfl hr)

private theorem src3286 : rows3286 = (r051200.drop 46).take 17 := by decide +kernel
theorem actual3286 (r : LabelGraph.Row) (hr : r ∈ rows3286) : r ∈ blockRows := by
  rw [src3286] at hr
  exact chunk51200 (mem_slice rfl hr)

private theorem src3287 : rows3287 = (r051200.drop 63).take 9 := by decide +kernel
theorem actual3287 (r : LabelGraph.Row) (hr : r ∈ rows3287) : r ∈ blockRows := by
  rw [src3287] at hr
  exact chunk51200 (mem_slice rfl hr)

private theorem src3288 : rows3288 = (r051200.drop 72).take 17 := by decide +kernel
theorem actual3288 (r : LabelGraph.Row) (hr : r ∈ rows3288) : r ∈ blockRows := by
  rw [src3288] at hr
  exact chunk51200 (mem_slice rfl hr)

private theorem src3289 : rows3289 = (r051200.drop 89).take 17 := by decide +kernel
theorem actual3289 (r : LabelGraph.Row) (hr : r ∈ rows3289) : r ∈ blockRows := by
  rw [src3289] at hr
  exact chunk51200 (mem_slice rfl hr)

private theorem src3290 : rows3290 = (r051200.drop 106).take 17 := by decide +kernel
theorem actual3290 (r : LabelGraph.Row) (hr : r ∈ rows3290) : r ∈ blockRows := by
  rw [src3290] at hr
  exact chunk51200 (mem_slice rfl hr)

private theorem src3291 : rows3291 = (r051200.drop 123).take 5 ++ (r051328.drop 0).take 12 := by decide +kernel
theorem actual3291 (r : LabelGraph.Row) (hr : r ∈ rows3291) : r ∈ blockRows := by
  rw [src3291] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51200 (mem_slice rfl h)) (fun h => chunk51328 (mem_slice rfl h))

private theorem src3292 : rows3292 = (r051328.drop 12).take 25 := by decide +kernel
theorem actual3292 (r : LabelGraph.Row) (hr : r ∈ rows3292) : r ∈ blockRows := by
  rw [src3292] at hr
  exact chunk51328 (mem_slice rfl hr)

private theorem src3293 : rows3293 = (r051328.drop 37).take 25 := by decide +kernel
theorem actual3293 (r : LabelGraph.Row) (hr : r ∈ rows3293) : r ∈ blockRows := by
  rw [src3293] at hr
  exact chunk51328 (mem_slice rfl hr)

private theorem src3294 : rows3294 = (r051328.drop 62).take 25 := by decide +kernel
theorem actual3294 (r : LabelGraph.Row) (hr : r ∈ rows3294) : r ∈ blockRows := by
  rw [src3294] at hr
  exact chunk51328 (mem_slice rfl hr)

private theorem src3295 : rows3295 = (r051328.drop 87).take 25 := by decide +kernel
theorem actual3295 (r : LabelGraph.Row) (hr : r ∈ rows3295) : r ∈ blockRows := by
  rw [src3295] at hr
  exact chunk51328 (mem_slice rfl hr)

private theorem src3296 : rows3296 = (r051328.drop 112).take 16 ++ (r051456.drop 0).take 1 := by decide +kernel
theorem actual3296 (r : LabelGraph.Row) (hr : r ∈ rows3296) : r ∈ blockRows := by
  rw [src3296] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51328 (mem_slice rfl h)) (fun h => chunk51456 (mem_slice rfl h))

private theorem src3297 : rows3297 = (r051456.drop 1).take 25 := by decide +kernel
theorem actual3297 (r : LabelGraph.Row) (hr : r ∈ rows3297) : r ∈ blockRows := by
  rw [src3297] at hr
  exact chunk51456 (mem_slice rfl hr)

theorem refl204 : ∀ r ∈ rows204, ∃ q ∈ rows3297, MirrorRow r q :=
  reflectRow_reached rows204 rows3297 (by decide +kernel)

theorem refl205 : ∀ r ∈ rows205, ∃ q ∈ rows3296, MirrorRow r q :=
  reflectRow_reached rows205 rows3296 (by decide +kernel)

theorem refl206 : ∀ r ∈ rows206, ∃ q ∈ rows3295, MirrorRow r q :=
  reflectRow_reached rows206 rows3295 (by decide +kernel)

theorem refl207 : ∀ r ∈ rows207, ∃ q ∈ rows3294, MirrorRow r q :=
  reflectRow_reached rows207 rows3294 (by decide +kernel)

theorem refl208 : ∀ r ∈ rows208, ∃ q ∈ rows3293, MirrorRow r q :=
  reflectRow_reached rows208 rows3293 (by decide +kernel)

theorem refl209 : ∀ r ∈ rows209, ∃ q ∈ rows3292, MirrorRow r q :=
  reflectRow_reached rows209 rows3292 (by decide +kernel)

theorem refl210 : ∀ r ∈ rows210, ∃ q ∈ rows3291, MirrorRow r q :=
  reflectRow_reached rows210 rows3291 (by decide +kernel)

theorem refl211 : ∀ r ∈ rows211, ∃ q ∈ rows3290, MirrorRow r q :=
  reflectRow_reached rows211 rows3290 (by decide +kernel)

theorem refl212 : ∀ r ∈ rows212, ∃ q ∈ rows3289, MirrorRow r q :=
  reflectRow_reached rows212 rows3289 (by decide +kernel)

theorem refl213 : ∀ r ∈ rows213, ∃ q ∈ rows3288, MirrorRow r q :=
  reflectRow_reached rows213 rows3288 (by decide +kernel)

theorem refl214 : ∀ r ∈ rows214, ∃ q ∈ rows3287, MirrorRow r q :=
  reflectRow_reached rows214 rows3287 (by decide +kernel)

theorem refl215 : ∀ r ∈ rows215, ∃ q ∈ rows3286, MirrorRow r q :=
  reflectRow_reached rows215 rows3286 (by decide +kernel)

theorem refl216 : ∀ r ∈ rows216, ∃ q ∈ rows3285, MirrorRow r q :=
  reflectRow_reached rows216 rows3285 (by decide +kernel)

theorem refl217 : ∀ r ∈ rows217, ∃ q ∈ rows3284, MirrorRow r q :=
  reflectRow_reached rows217 rows3284 (by decide +kernel)

theorem refl218 : ∀ r ∈ rows218, ∃ q ∈ rows3283, MirrorRow r q :=
  reflectRow_reached rows218 rows3283 (by decide +kernel)

theorem refl219 : ∀ r ∈ rows219, ∃ q ∈ rows3282, MirrorRow r q :=
  reflectRow_reached rows219 rows3282 (by decide +kernel)

theorem refl220 : ∀ r ∈ rows220, ∃ q ∈ rows3281, MirrorRow r q :=
  reflectRow_reached rows220 rows3281 (by decide +kernel)

theorem refl221 : ∀ r ∈ rows221, ∃ q ∈ rows3280, MirrorRow r q :=
  reflectRow_reached rows221 rows3280 (by decide +kernel)

theorem refl222 : ∀ r ∈ rows222, ∃ q ∈ rows3279, MirrorRow r q :=
  reflectRow_reached rows222 rows3279 (by decide +kernel)

theorem refl223 : ∀ r ∈ rows223, ∃ q ∈ rows3278, MirrorRow r q :=
  reflectRow_reached rows223 rows3278 (by decide +kernel)

theorem refl224 : ∀ r ∈ rows224, ∃ q ∈ rows3277, MirrorRow r q :=
  reflectRow_reached rows224 rows3277 (by decide +kernel)

theorem refl225 : ∀ r ∈ rows225, ∃ q ∈ rows3276, MirrorRow r q :=
  reflectRow_reached rows225 rows3276 (by decide +kernel)

theorem refl226 : ∀ r ∈ rows226, ∃ q ∈ rows3275, MirrorRow r q :=
  reflectRow_reached rows226 rows3275 (by decide +kernel)

theorem refl227 : ∀ r ∈ rows227, ∃ q ∈ rows3274, MirrorRow r q :=
  reflectRow_reached rows227 rows3274 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair204 : RangePair 204 205 :=
  onePair 204 (pair_covered ret_all_complete scope ranks204 linked (by decide +kernel) 204 22 (by decide)
    rows204 rows3297 actual204 actual3297 refl204 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check204))

private theorem pair205 : RangePair 205 206 :=
  onePair 205 (pair_covered ret_all_complete scope ranks205 linked (by decide +kernel) 205 22 (by decide)
    rows205 rows3296 actual205 actual3296 refl205 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check205))

private theorem pair206 : RangePair 206 207 :=
  onePair 206 (pair_covered ret_all_complete scope ranks206 linked (by decide +kernel) 206 22 (by decide)
    rows206 rows3295 actual206 actual3295 refl206 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check206))

private theorem pair207 : RangePair 207 208 :=
  onePair 207 (pair_covered ret_all_complete scope ranks207 linked (by decide +kernel) 207 22 (by decide)
    rows207 rows3294 actual207 actual3294 refl207 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check207))

private theorem pair208 : RangePair 208 209 :=
  onePair 208 (pair_covered ret_all_complete scope ranks208 linked (by decide +kernel) 208 22 (by decide)
    rows208 rows3293 actual208 actual3293 refl208 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check208))

private theorem pair209 : RangePair 209 210 :=
  onePair 209 (pair_covered ret_all_complete scope ranks209 linked (by decide +kernel) 209 22 (by decide)
    rows209 rows3292 actual209 actual3292 refl209 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check209))

private theorem pair210 : RangePair 210 211 :=
  onePair 210 (pair_covered ret_all_complete scope ranks210 linked (by decide +kernel) 210 22 (by decide)
    rows210 rows3291 actual210 actual3291 refl210 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check210))

private theorem pair211 : RangePair 211 212 :=
  onePair 211 (pair_covered ret_all_complete scope ranks211 linked (by decide +kernel) 211 22 (by decide)
    rows211 rows3290 actual211 actual3290 refl211 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check211))

private theorem pair212 : RangePair 212 213 :=
  onePair 212 (pair_covered ret_all_complete scope ranks212 linked (by decide +kernel) 212 22 (by decide)
    rows212 rows3289 actual212 actual3289 refl212 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check212))

private theorem pair213 : RangePair 213 214 :=
  onePair 213 (pair_covered ret_all_complete scope ranks213 linked (by decide +kernel) 213 22 (by decide)
    rows213 rows3288 actual213 actual3288 refl213 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check213))

private theorem pair214 : RangePair 214 215 :=
  onePair 214 (pair_covered ret_all_complete scope ranks214 linked (by decide +kernel) 214 22 (by decide)
    rows214 rows3287 actual214 actual3287 refl214 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check214))

private theorem pair215 : RangePair 215 216 :=
  onePair 215 (pair_covered ret_all_complete scope ranks215 linked (by decide +kernel) 215 22 (by decide)
    rows215 rows3286 actual215 actual3286 refl215 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check215))

private theorem pair216 : RangePair 216 217 :=
  onePair 216 (pair_covered ret_all_complete scope ranks216 linked (by decide +kernel) 216 22 (by decide)
    rows216 rows3285 actual216 actual3285 refl216 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check216))

private theorem pair217 : RangePair 217 218 :=
  onePair 217 (pair_covered ret_all_complete scope ranks217 linked (by decide +kernel) 217 22 (by decide)
    rows217 rows3284 actual217 actual3284 refl217 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check217))

private theorem pair218 : RangePair 218 219 :=
  onePair 218 (pair_covered ret_all_complete scope ranks218 linked (by decide +kernel) 218 22 (by decide)
    rows218 rows3283 actual218 actual3283 refl218 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check218))

private theorem pair219 : RangePair 219 220 :=
  onePair 219 (pair_covered ret_all_complete scope ranks219 linked (by decide +kernel) 219 22 (by decide)
    rows219 rows3282 actual219 actual3282 refl219 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check219))

private theorem pair220 : RangePair 220 221 :=
  onePair 220 (pair_covered ret_all_complete scope ranks220 linked (by decide +kernel) 220 22 (by decide)
    rows220 rows3281 actual220 actual3281 refl220 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check220))

private theorem pair221 : RangePair 221 222 :=
  onePair 221 (pair_covered ret_all_complete scope ranks221 linked (by decide +kernel) 221 22 (by decide)
    rows221 rows3280 actual221 actual3280 refl221 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check221))

private theorem pair222 : RangePair 222 223 :=
  onePair 222 (pair_covered ret_all_complete scope ranks222 linked (by decide +kernel) 222 22 (by decide)
    rows222 rows3279 actual222 actual3279 refl222 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check222))

private theorem pair223 : RangePair 223 224 :=
  onePair 223 (pair_covered ret_all_complete scope ranks223 linked (by decide +kernel) 223 22 (by decide)
    rows223 rows3278 actual223 actual3278 refl223 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check223))

private theorem pair224 : RangePair 224 225 :=
  onePair 224 (pair_covered ret_all_complete scope ranks224 linked (by decide +kernel) 224 22 (by decide)
    rows224 rows3277 actual224 actual3277 refl224 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check224))

private theorem pair225 : RangePair 225 226 :=
  onePair 225 (pair_covered ret_all_complete scope ranks225 linked (by decide +kernel) 225 22 (by decide)
    rows225 rows3276 actual225 actual3276 refl225 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check225))

private theorem pair226 : RangePair 226 227 :=
  onePair 226 (pair_covered ret_all_complete scope ranks226 linked (by decide +kernel) 226 22 (by decide)
    rows226 rows3275 actual226 actual3275 refl226 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check226))

private theorem pair227 : RangePair 227 228 :=
  onePair 227 (pair_covered ret_all_complete scope ranks227 linked (by decide +kernel) 227 22 (by decide)
    rows227 rows3274 actual227 actual3274 refl227 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check227))

theorem complete : RangePair 204 228 := 
  (joinPair (joinPair (joinPair (joinPair pair204 (joinPair pair205 pair206)) (joinPair pair207 (joinPair pair208 pair209))) (joinPair (joinPair pair210 (joinPair pair211 pair212)) (joinPair pair213 (joinPair pair214 pair215)))) (joinPair (joinPair (joinPair pair216 (joinPair pair217 pair218)) (joinPair pair219 (joinPair pair220 pair221))) (joinPair (joinPair pair222 (joinPair pair223 pair224)) (joinPair pair225 (joinPair pair226 pair227)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0204_0228
