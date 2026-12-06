import Zimin.F42.BlockCatalogue.UpperBlocks.B0254_0271.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0254_0271
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk5248 {r : LabelGraph.Row} (h : r ∈ r005248) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk5376 {r : LabelGraph.Row} (h : r ∈ r005376) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk5504 {r : LabelGraph.Row} (h : r ∈ r005504) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk5632 {r : LabelGraph.Row} (h : r ∈ r005632) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk50048 {r : LabelGraph.Row} (h : r ∈ r050048) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50176 {r : LabelGraph.Row} (h : r ∈ r050176) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50304 {r : LabelGraph.Row} (h : r ∈ r050304) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk50432 {r : LabelGraph.Row} (h : r ∈ r050432) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src254 : rows254 = (r005248.drop 126).take 2 ++ (r005376.drop 0).take 23 := by decide +kernel
theorem actual254 (r : LabelGraph.Row) (hr : r ∈ rows254) : r ∈ blockRows := by
  rw [src254] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk5248 (mem_slice rfl h)) (fun h => chunk5376 (mem_slice rfl h))

private theorem src255 : rows255 = (r005376.drop 23).take 25 := by decide +kernel
theorem actual255 (r : LabelGraph.Row) (hr : r ∈ rows255) : r ∈ blockRows := by
  rw [src255] at hr
  exact chunk5376 (mem_slice rfl hr)

private theorem src256 : rows256 = (r005376.drop 48).take 17 := by decide +kernel
theorem actual256 (r : LabelGraph.Row) (hr : r ∈ rows256) : r ∈ blockRows := by
  rw [src256] at hr
  exact chunk5376 (mem_slice rfl hr)

private theorem src257 : rows257 = (r005376.drop 65).take 25 := by decide +kernel
theorem actual257 (r : LabelGraph.Row) (hr : r ∈ rows257) : r ∈ blockRows := by
  rw [src257] at hr
  exact chunk5376 (mem_slice rfl hr)

private theorem src258 : rows258 = (r005376.drop 90).take 25 := by decide +kernel
theorem actual258 (r : LabelGraph.Row) (hr : r ∈ rows258) : r ∈ blockRows := by
  rw [src258] at hr
  exact chunk5376 (mem_slice rfl hr)

private theorem src259 : rows259 = (r005376.drop 115).take 9 := by decide +kernel
theorem actual259 (r : LabelGraph.Row) (hr : r ∈ rows259) : r ∈ blockRows := by
  rw [src259] at hr
  exact chunk5376 (mem_slice rfl hr)

private theorem src260 : rows260 = (r005376.drop 124).take 4 ++ (r005504.drop 0).take 13 := by decide +kernel
theorem actual260 (r : LabelGraph.Row) (hr : r ∈ rows260) : r ∈ blockRows := by
  rw [src260] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk5376 (mem_slice rfl h)) (fun h => chunk5504 (mem_slice rfl h))

private theorem src261 : rows261 = (r005504.drop 13).take 17 := by decide +kernel
theorem actual261 (r : LabelGraph.Row) (hr : r ∈ rows261) : r ∈ blockRows := by
  rw [src261] at hr
  exact chunk5504 (mem_slice rfl hr)

private theorem src262 : rows262 = (r005504.drop 30).take 25 := by decide +kernel
theorem actual262 (r : LabelGraph.Row) (hr : r ∈ rows262) : r ∈ blockRows := by
  rw [src262] at hr
  exact chunk5504 (mem_slice rfl hr)

private theorem src263 : rows263 = (r005504.drop 55).take 25 := by decide +kernel
theorem actual263 (r : LabelGraph.Row) (hr : r ∈ rows263) : r ∈ blockRows := by
  rw [src263] at hr
  exact chunk5504 (mem_slice rfl hr)

private theorem src264 : rows264 = (r005504.drop 80).take 17 := by decide +kernel
theorem actual264 (r : LabelGraph.Row) (hr : r ∈ rows264) : r ∈ blockRows := by
  rw [src264] at hr
  exact chunk5504 (mem_slice rfl hr)

private theorem src265 : rows265 = (r005504.drop 97).take 17 := by decide +kernel
theorem actual265 (r : LabelGraph.Row) (hr : r ∈ rows265) : r ∈ blockRows := by
  rw [src265] at hr
  exact chunk5504 (mem_slice rfl hr)

private theorem src266 : rows266 = (r005504.drop 114).take 14 ++ (r005632.drop 0).take 3 := by decide +kernel
theorem actual266 (r : LabelGraph.Row) (hr : r ∈ rows266) : r ∈ blockRows := by
  rw [src266] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk5504 (mem_slice rfl h)) (fun h => chunk5632 (mem_slice rfl h))

private theorem src267 : rows267 = (r005632.drop 3).take 25 := by decide +kernel
theorem actual267 (r : LabelGraph.Row) (hr : r ∈ rows267) : r ∈ blockRows := by
  rw [src267] at hr
  exact chunk5632 (mem_slice rfl hr)

private theorem src268 : rows268 = (r005632.drop 28).take 25 := by decide +kernel
theorem actual268 (r : LabelGraph.Row) (hr : r ∈ rows268) : r ∈ blockRows := by
  rw [src268] at hr
  exact chunk5632 (mem_slice rfl hr)

private theorem src269 : rows269 = (r005632.drop 53).take 25 := by decide +kernel
theorem actual269 (r : LabelGraph.Row) (hr : r ∈ rows269) : r ∈ blockRows := by
  rw [src269] at hr
  exact chunk5632 (mem_slice rfl hr)

private theorem src270 : rows270 = (r005632.drop 78).take 17 := by decide +kernel
theorem actual270 (r : LabelGraph.Row) (hr : r ∈ rows270) : r ∈ blockRows := by
  rw [src270] at hr
  exact chunk5632 (mem_slice rfl hr)

private theorem src3231 : rows3231 = (r050048.drop 39).take 17 := by decide +kernel
theorem actual3231 (r : LabelGraph.Row) (hr : r ∈ rows3231) : r ∈ blockRows := by
  rw [src3231] at hr
  exact chunk50048 (mem_slice rfl hr)

private theorem src3232 : rows3232 = (r050048.drop 56).take 25 := by decide +kernel
theorem actual3232 (r : LabelGraph.Row) (hr : r ∈ rows3232) : r ∈ blockRows := by
  rw [src3232] at hr
  exact chunk50048 (mem_slice rfl hr)

private theorem src3233 : rows3233 = (r050048.drop 81).take 25 := by decide +kernel
theorem actual3233 (r : LabelGraph.Row) (hr : r ∈ rows3233) : r ∈ blockRows := by
  rw [src3233] at hr
  exact chunk50048 (mem_slice rfl hr)

private theorem src3234 : rows3234 = (r050048.drop 106).take 22 ++ (r050176.drop 0).take 3 := by decide +kernel
theorem actual3234 (r : LabelGraph.Row) (hr : r ∈ rows3234) : r ∈ blockRows := by
  rw [src3234] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50048 (mem_slice rfl h)) (fun h => chunk50176 (mem_slice rfl h))

private theorem src3235 : rows3235 = (r050176.drop 3).take 17 := by decide +kernel
theorem actual3235 (r : LabelGraph.Row) (hr : r ∈ rows3235) : r ∈ blockRows := by
  rw [src3235] at hr
  exact chunk50176 (mem_slice rfl hr)

private theorem src3236 : rows3236 = (r050176.drop 20).take 17 := by decide +kernel
theorem actual3236 (r : LabelGraph.Row) (hr : r ∈ rows3236) : r ∈ blockRows := by
  rw [src3236] at hr
  exact chunk50176 (mem_slice rfl hr)

private theorem src3237 : rows3237 = (r050176.drop 37).take 17 := by decide +kernel
theorem actual3237 (r : LabelGraph.Row) (hr : r ∈ rows3237) : r ∈ blockRows := by
  rw [src3237] at hr
  exact chunk50176 (mem_slice rfl hr)

private theorem src3238 : rows3238 = (r050176.drop 54).take 25 := by decide +kernel
theorem actual3238 (r : LabelGraph.Row) (hr : r ∈ rows3238) : r ∈ blockRows := by
  rw [src3238] at hr
  exact chunk50176 (mem_slice rfl hr)

private theorem src3239 : rows3239 = (r050176.drop 79).take 25 := by decide +kernel
theorem actual3239 (r : LabelGraph.Row) (hr : r ∈ rows3239) : r ∈ blockRows := by
  rw [src3239] at hr
  exact chunk50176 (mem_slice rfl hr)

private theorem src3240 : rows3240 = (r050176.drop 104).take 17 := by decide +kernel
theorem actual3240 (r : LabelGraph.Row) (hr : r ∈ rows3240) : r ∈ blockRows := by
  rw [src3240] at hr
  exact chunk50176 (mem_slice rfl hr)

private theorem src3241 : rows3241 = (r050176.drop 121).take 7 ++ (r050304.drop 0).take 10 := by decide +kernel
theorem actual3241 (r : LabelGraph.Row) (hr : r ∈ rows3241) : r ∈ blockRows := by
  rw [src3241] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50176 (mem_slice rfl h)) (fun h => chunk50304 (mem_slice rfl h))

private theorem src3242 : rows3242 = (r050304.drop 10).take 9 := by decide +kernel
theorem actual3242 (r : LabelGraph.Row) (hr : r ∈ rows3242) : r ∈ blockRows := by
  rw [src3242] at hr
  exact chunk50304 (mem_slice rfl hr)

private theorem src3243 : rows3243 = (r050304.drop 19).take 25 := by decide +kernel
theorem actual3243 (r : LabelGraph.Row) (hr : r ∈ rows3243) : r ∈ blockRows := by
  rw [src3243] at hr
  exact chunk50304 (mem_slice rfl hr)

private theorem src3244 : rows3244 = (r050304.drop 44).take 25 := by decide +kernel
theorem actual3244 (r : LabelGraph.Row) (hr : r ∈ rows3244) : r ∈ blockRows := by
  rw [src3244] at hr
  exact chunk50304 (mem_slice rfl hr)

private theorem src3245 : rows3245 = (r050304.drop 69).take 17 := by decide +kernel
theorem actual3245 (r : LabelGraph.Row) (hr : r ∈ rows3245) : r ∈ blockRows := by
  rw [src3245] at hr
  exact chunk50304 (mem_slice rfl hr)

private theorem src3246 : rows3246 = (r050304.drop 86).take 25 := by decide +kernel
theorem actual3246 (r : LabelGraph.Row) (hr : r ∈ rows3246) : r ∈ blockRows := by
  rw [src3246] at hr
  exact chunk50304 (mem_slice rfl hr)

private theorem src3247 : rows3247 = (r050304.drop 111).take 17 ++ (r050432.drop 0).take 8 := by decide +kernel
theorem actual3247 (r : LabelGraph.Row) (hr : r ∈ rows3247) : r ∈ blockRows := by
  rw [src3247] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk50304 (mem_slice rfl h)) (fun h => chunk50432 (mem_slice rfl h))

theorem refl254 : ∀ r ∈ rows254, ∃ q ∈ rows3247, MirrorRow r q :=
  reflectRow_reached rows254 rows3247 (by decide +kernel)

theorem refl255 : ∀ r ∈ rows255, ∃ q ∈ rows3246, MirrorRow r q :=
  reflectRow_reached rows255 rows3246 (by decide +kernel)

theorem refl256 : ∀ r ∈ rows256, ∃ q ∈ rows3245, MirrorRow r q :=
  reflectRow_reached rows256 rows3245 (by decide +kernel)

theorem refl257 : ∀ r ∈ rows257, ∃ q ∈ rows3244, MirrorRow r q :=
  reflectRow_reached rows257 rows3244 (by decide +kernel)

theorem refl258 : ∀ r ∈ rows258, ∃ q ∈ rows3243, MirrorRow r q :=
  reflectRow_reached rows258 rows3243 (by decide +kernel)

theorem refl259 : ∀ r ∈ rows259, ∃ q ∈ rows3242, MirrorRow r q :=
  reflectRow_reached rows259 rows3242 (by decide +kernel)

theorem refl260 : ∀ r ∈ rows260, ∃ q ∈ rows3241, MirrorRow r q :=
  reflectRow_reached rows260 rows3241 (by decide +kernel)

theorem refl261 : ∀ r ∈ rows261, ∃ q ∈ rows3240, MirrorRow r q :=
  reflectRow_reached rows261 rows3240 (by decide +kernel)

theorem refl262 : ∀ r ∈ rows262, ∃ q ∈ rows3239, MirrorRow r q :=
  reflectRow_reached rows262 rows3239 (by decide +kernel)

theorem refl263 : ∀ r ∈ rows263, ∃ q ∈ rows3238, MirrorRow r q :=
  reflectRow_reached rows263 rows3238 (by decide +kernel)

theorem refl264 : ∀ r ∈ rows264, ∃ q ∈ rows3237, MirrorRow r q :=
  reflectRow_reached rows264 rows3237 (by decide +kernel)

theorem refl265 : ∀ r ∈ rows265, ∃ q ∈ rows3236, MirrorRow r q :=
  reflectRow_reached rows265 rows3236 (by decide +kernel)

theorem refl266 : ∀ r ∈ rows266, ∃ q ∈ rows3235, MirrorRow r q :=
  reflectRow_reached rows266 rows3235 (by decide +kernel)

theorem refl267 : ∀ r ∈ rows267, ∃ q ∈ rows3234, MirrorRow r q :=
  reflectRow_reached rows267 rows3234 (by decide +kernel)

theorem refl268 : ∀ r ∈ rows268, ∃ q ∈ rows3233, MirrorRow r q :=
  reflectRow_reached rows268 rows3233 (by decide +kernel)

theorem refl269 : ∀ r ∈ rows269, ∃ q ∈ rows3232, MirrorRow r q :=
  reflectRow_reached rows269 rows3232 (by decide +kernel)

theorem refl270 : ∀ r ∈ rows270, ∃ q ∈ rows3231, MirrorRow r q :=
  reflectRow_reached rows270 rows3231 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair254 : RangePair 254 255 :=
  onePair 254 (pair_covered ret_all_complete scope ranks254 linked (by decide +kernel) 254 22 (by decide)
    rows254 rows3247 actual254 actual3247 refl254 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check254))

private theorem pair255 : RangePair 255 256 :=
  onePair 255 (pair_covered ret_all_complete scope ranks255 linked (by decide +kernel) 255 22 (by decide)
    rows255 rows3246 actual255 actual3246 refl255 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check255))

private theorem pair256 : RangePair 256 257 :=
  onePair 256 (pair_covered ret_all_complete scope ranks256 linked (by decide +kernel) 256 22 (by decide)
    rows256 rows3245 actual256 actual3245 refl256 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check256))

private theorem pair257 : RangePair 257 258 :=
  onePair 257 (pair_covered ret_all_complete scope ranks257 linked (by decide +kernel) 257 22 (by decide)
    rows257 rows3244 actual257 actual3244 refl257 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check257))

private theorem pair258 : RangePair 258 259 :=
  onePair 258 (pair_covered ret_all_complete scope ranks258 linked (by decide +kernel) 258 22 (by decide)
    rows258 rows3243 actual258 actual3243 refl258 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check258))

private theorem pair259 : RangePair 259 260 :=
  onePair 259 (pair_covered ret_all_complete scope ranks259 linked (by decide +kernel) 259 22 (by decide)
    rows259 rows3242 actual259 actual3242 refl259 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check259))

private theorem pair260 : RangePair 260 261 :=
  onePair 260 (pair_covered ret_all_complete scope ranks260 linked (by decide +kernel) 260 22 (by decide)
    rows260 rows3241 actual260 actual3241 refl260 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check260))

private theorem pair261 : RangePair 261 262 :=
  onePair 261 (pair_covered ret_all_complete scope ranks261 linked (by decide +kernel) 261 22 (by decide)
    rows261 rows3240 actual261 actual3240 refl261 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check261))

private theorem pair262 : RangePair 262 263 :=
  onePair 262 (pair_covered ret_all_complete scope ranks262 linked (by decide +kernel) 262 22 (by decide)
    rows262 rows3239 actual262 actual3239 refl262 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check262))

private theorem pair263 : RangePair 263 264 :=
  onePair 263 (pair_covered ret_all_complete scope ranks263 linked (by decide +kernel) 263 22 (by decide)
    rows263 rows3238 actual263 actual3238 refl263 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check263))

private theorem pair264 : RangePair 264 265 :=
  onePair 264 (pair_covered ret_all_complete scope ranks264 linked (by decide +kernel) 264 22 (by decide)
    rows264 rows3237 actual264 actual3237 refl264 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check264))

private theorem pair265 : RangePair 265 266 :=
  onePair 265 (pair_covered ret_all_complete scope ranks265 linked (by decide +kernel) 265 22 (by decide)
    rows265 rows3236 actual265 actual3236 refl265 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check265))

private theorem pair266 : RangePair 266 267 :=
  onePair 266 (pair_covered ret_all_complete scope ranks266 linked (by decide +kernel) 266 22 (by decide)
    rows266 rows3235 actual266 actual3235 refl266 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check266))

private theorem pair267 : RangePair 267 268 :=
  onePair 267 (pair_covered ret_all_complete scope ranks267 linked (by decide +kernel) 267 22 (by decide)
    rows267 rows3234 actual267 actual3234 refl267 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check267))

private theorem pair268 : RangePair 268 269 :=
  onePair 268 (pair_covered ret_all_complete scope ranks268 linked (by decide +kernel) 268 22 (by decide)
    rows268 rows3233 actual268 actual3233 refl268 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check268))

private theorem pair269 : RangePair 269 270 :=
  onePair 269 (pair_covered ret_all_complete scope ranks269 linked (by decide +kernel) 269 22 (by decide)
    rows269 rows3232 actual269 actual3232 refl269 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check269))

private theorem pair270 : RangePair 270 271 :=
  onePair 270 (pair_covered ret_all_complete scope ranks270 linked (by decide +kernel) 270 22 (by decide)
    rows270 rows3231 actual270 actual3231 refl270 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check270))

theorem complete : RangePair 254 271 := 
  (joinPair (joinPair (joinPair (joinPair pair254 pair255) (joinPair pair256 pair257)) (joinPair (joinPair pair258 pair259) (joinPair pair260 pair261))) (joinPair (joinPair (joinPair pair262 pair263) (joinPair pair264 pair265)) (joinPair (joinPair pair266 pair267) (joinPair pair268 (joinPair pair269 pair270)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0254_0271
