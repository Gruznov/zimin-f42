import Zimin.F42.BlockCatalogue.UpperBlocks.B0307_0323.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0307_0323
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk6400 {r : LabelGraph.Row} (h : r ∈ r006400) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6528 {r : LabelGraph.Row} (h : r ∈ r006528) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6656 {r : LabelGraph.Row} (h : r ∈ r006656) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6784 {r : LabelGraph.Row} (h : r ∈ r006784) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk48896 {r : LabelGraph.Row} (h : r ∈ r048896) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk49024 {r : LabelGraph.Row} (h : r ∈ r049024) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk49152 {r : LabelGraph.Row} (h : r ∈ r049152) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk49280 {r : LabelGraph.Row} (h : r ∈ r049280) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src307 : rows307 = (r006400.drop 67).take 17 := by decide +kernel
theorem actual307 (r : LabelGraph.Row) (hr : r ∈ rows307) : r ∈ blockRows := by
  rw [src307] at hr
  exact chunk6400 (mem_slice rfl hr)

private theorem src308 : rows308 = (r006400.drop 84).take 25 := by decide +kernel
theorem actual308 (r : LabelGraph.Row) (hr : r ∈ rows308) : r ∈ blockRows := by
  rw [src308] at hr
  exact chunk6400 (mem_slice rfl hr)

private theorem src309 : rows309 = (r006400.drop 109).take 19 ++ (r006528.drop 0).take 6 := by decide +kernel
theorem actual309 (r : LabelGraph.Row) (hr : r ∈ rows309) : r ∈ blockRows := by
  rw [src309] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6400 (mem_slice rfl h)) (fun h => chunk6528 (mem_slice rfl h))

private theorem src310 : rows310 = (r006528.drop 6).take 25 := by decide +kernel
theorem actual310 (r : LabelGraph.Row) (hr : r ∈ rows310) : r ∈ blockRows := by
  rw [src310] at hr
  exact chunk6528 (mem_slice rfl hr)

private theorem src311 : rows311 = (r006528.drop 31).take 17 := by decide +kernel
theorem actual311 (r : LabelGraph.Row) (hr : r ∈ rows311) : r ∈ blockRows := by
  rw [src311] at hr
  exact chunk6528 (mem_slice rfl hr)

private theorem src312 : rows312 = (r006528.drop 48).take 17 := by decide +kernel
theorem actual312 (r : LabelGraph.Row) (hr : r ∈ rows312) : r ∈ blockRows := by
  rw [src312] at hr
  exact chunk6528 (mem_slice rfl hr)

private theorem src313 : rows313 = (r006528.drop 65).take 17 := by decide +kernel
theorem actual313 (r : LabelGraph.Row) (hr : r ∈ rows313) : r ∈ blockRows := by
  rw [src313] at hr
  exact chunk6528 (mem_slice rfl hr)

private theorem src314 : rows314 = (r006528.drop 82).take 17 := by decide +kernel
theorem actual314 (r : LabelGraph.Row) (hr : r ∈ rows314) : r ∈ blockRows := by
  rw [src314] at hr
  exact chunk6528 (mem_slice rfl hr)

private theorem src315 : rows315 = (r006528.drop 99).take 25 := by decide +kernel
theorem actual315 (r : LabelGraph.Row) (hr : r ∈ rows315) : r ∈ blockRows := by
  rw [src315] at hr
  exact chunk6528 (mem_slice rfl hr)

private theorem src316 : rows316 = (r006528.drop 124).take 4 ++ (r006656.drop 0).take 21 := by decide +kernel
theorem actual316 (r : LabelGraph.Row) (hr : r ∈ rows316) : r ∈ blockRows := by
  rw [src316] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6528 (mem_slice rfl h)) (fun h => chunk6656 (mem_slice rfl h))

private theorem src317 : rows317 = (r006656.drop 21).take 25 := by decide +kernel
theorem actual317 (r : LabelGraph.Row) (hr : r ∈ rows317) : r ∈ blockRows := by
  rw [src317] at hr
  exact chunk6656 (mem_slice rfl hr)

private theorem src318 : rows318 = (r006656.drop 46).take 25 := by decide +kernel
theorem actual318 (r : LabelGraph.Row) (hr : r ∈ rows318) : r ∈ blockRows := by
  rw [src318] at hr
  exact chunk6656 (mem_slice rfl hr)

private theorem src319 : rows319 = (r006656.drop 71).take 17 := by decide +kernel
theorem actual319 (r : LabelGraph.Row) (hr : r ∈ rows319) : r ∈ blockRows := by
  rw [src319] at hr
  exact chunk6656 (mem_slice rfl hr)

private theorem src320 : rows320 = (r006656.drop 88).take 25 := by decide +kernel
theorem actual320 (r : LabelGraph.Row) (hr : r ∈ rows320) : r ∈ blockRows := by
  rw [src320] at hr
  exact chunk6656 (mem_slice rfl hr)

private theorem src321 : rows321 = (r006656.drop 113).take 15 ++ (r006784.drop 0).take 2 := by decide +kernel
theorem actual321 (r : LabelGraph.Row) (hr : r ∈ rows321) : r ∈ blockRows := by
  rw [src321] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6656 (mem_slice rfl h)) (fun h => chunk6784 (mem_slice rfl h))

private theorem src322 : rows322 = (r006784.drop 2).take 17 := by decide +kernel
theorem actual322 (r : LabelGraph.Row) (hr : r ∈ rows322) : r ∈ blockRows := by
  rw [src322] at hr
  exact chunk6784 (mem_slice rfl hr)

private theorem src3179 : rows3179 = (r048896.drop 115).take 13 ++ (r049024.drop 0).take 4 := by decide +kernel
theorem actual3179 (r : LabelGraph.Row) (hr : r ∈ rows3179) : r ∈ blockRows := by
  rw [src3179] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk48896 (mem_slice rfl h)) (fun h => chunk49024 (mem_slice rfl h))

private theorem src3180 : rows3180 = (r049024.drop 4).take 17 := by decide +kernel
theorem actual3180 (r : LabelGraph.Row) (hr : r ∈ rows3180) : r ∈ blockRows := by
  rw [src3180] at hr
  exact chunk49024 (mem_slice rfl hr)

private theorem src3181 : rows3181 = (r049024.drop 21).take 25 := by decide +kernel
theorem actual3181 (r : LabelGraph.Row) (hr : r ∈ rows3181) : r ∈ blockRows := by
  rw [src3181] at hr
  exact chunk49024 (mem_slice rfl hr)

private theorem src3182 : rows3182 = (r049024.drop 46).take 17 := by decide +kernel
theorem actual3182 (r : LabelGraph.Row) (hr : r ∈ rows3182) : r ∈ blockRows := by
  rw [src3182] at hr
  exact chunk49024 (mem_slice rfl hr)

private theorem src3183 : rows3183 = (r049024.drop 63).take 25 := by decide +kernel
theorem actual3183 (r : LabelGraph.Row) (hr : r ∈ rows3183) : r ∈ blockRows := by
  rw [src3183] at hr
  exact chunk49024 (mem_slice rfl hr)

private theorem src3184 : rows3184 = (r049024.drop 88).take 25 := by decide +kernel
theorem actual3184 (r : LabelGraph.Row) (hr : r ∈ rows3184) : r ∈ blockRows := by
  rw [src3184] at hr
  exact chunk49024 (mem_slice rfl hr)

private theorem src3185 : rows3185 = (r049024.drop 113).take 15 ++ (r049152.drop 0).take 10 := by decide +kernel
theorem actual3185 (r : LabelGraph.Row) (hr : r ∈ rows3185) : r ∈ blockRows := by
  rw [src3185] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk49024 (mem_slice rfl h)) (fun h => chunk49152 (mem_slice rfl h))

private theorem src3186 : rows3186 = (r049152.drop 10).take 25 := by decide +kernel
theorem actual3186 (r : LabelGraph.Row) (hr : r ∈ rows3186) : r ∈ blockRows := by
  rw [src3186] at hr
  exact chunk49152 (mem_slice rfl hr)

private theorem src3187 : rows3187 = (r049152.drop 35).take 17 := by decide +kernel
theorem actual3187 (r : LabelGraph.Row) (hr : r ∈ rows3187) : r ∈ blockRows := by
  rw [src3187] at hr
  exact chunk49152 (mem_slice rfl hr)

private theorem src3188 : rows3188 = (r049152.drop 52).take 17 := by decide +kernel
theorem actual3188 (r : LabelGraph.Row) (hr : r ∈ rows3188) : r ∈ blockRows := by
  rw [src3188] at hr
  exact chunk49152 (mem_slice rfl hr)

private theorem src3189 : rows3189 = (r049152.drop 69).take 17 := by decide +kernel
theorem actual3189 (r : LabelGraph.Row) (hr : r ∈ rows3189) : r ∈ blockRows := by
  rw [src3189] at hr
  exact chunk49152 (mem_slice rfl hr)

private theorem src3190 : rows3190 = (r049152.drop 86).take 17 := by decide +kernel
theorem actual3190 (r : LabelGraph.Row) (hr : r ∈ rows3190) : r ∈ blockRows := by
  rw [src3190] at hr
  exact chunk49152 (mem_slice rfl hr)

private theorem src3191 : rows3191 = (r049152.drop 103).take 25 := by decide +kernel
theorem actual3191 (r : LabelGraph.Row) (hr : r ∈ rows3191) : r ∈ blockRows := by
  rw [src3191] at hr
  exact chunk49152 (mem_slice rfl hr)

private theorem src3192 : rows3192 = (r049280.drop 0).take 25 := by decide +kernel
theorem actual3192 (r : LabelGraph.Row) (hr : r ∈ rows3192) : r ∈ blockRows := by
  rw [src3192] at hr
  exact chunk49280 (mem_slice rfl hr)

private theorem src3193 : rows3193 = (r049280.drop 25).take 25 := by decide +kernel
theorem actual3193 (r : LabelGraph.Row) (hr : r ∈ rows3193) : r ∈ blockRows := by
  rw [src3193] at hr
  exact chunk49280 (mem_slice rfl hr)

private theorem src3194 : rows3194 = (r049280.drop 50).take 17 := by decide +kernel
theorem actual3194 (r : LabelGraph.Row) (hr : r ∈ rows3194) : r ∈ blockRows := by
  rw [src3194] at hr
  exact chunk49280 (mem_slice rfl hr)

theorem refl307 : ∀ r ∈ rows307, ∃ q ∈ rows3194, MirrorRow r q :=
  reflectRow_reached rows307 rows3194 (by decide +kernel)

theorem refl308 : ∀ r ∈ rows308, ∃ q ∈ rows3193, MirrorRow r q :=
  reflectRow_reached rows308 rows3193 (by decide +kernel)

theorem refl309 : ∀ r ∈ rows309, ∃ q ∈ rows3192, MirrorRow r q :=
  reflectRow_reached rows309 rows3192 (by decide +kernel)

theorem refl310 : ∀ r ∈ rows310, ∃ q ∈ rows3191, MirrorRow r q :=
  reflectRow_reached rows310 rows3191 (by decide +kernel)

theorem refl311 : ∀ r ∈ rows311, ∃ q ∈ rows3190, MirrorRow r q :=
  reflectRow_reached rows311 rows3190 (by decide +kernel)

theorem refl312 : ∀ r ∈ rows312, ∃ q ∈ rows3189, MirrorRow r q :=
  reflectRow_reached rows312 rows3189 (by decide +kernel)

theorem refl313 : ∀ r ∈ rows313, ∃ q ∈ rows3188, MirrorRow r q :=
  reflectRow_reached rows313 rows3188 (by decide +kernel)

theorem refl314 : ∀ r ∈ rows314, ∃ q ∈ rows3187, MirrorRow r q :=
  reflectRow_reached rows314 rows3187 (by decide +kernel)

theorem refl315 : ∀ r ∈ rows315, ∃ q ∈ rows3186, MirrorRow r q :=
  reflectRow_reached rows315 rows3186 (by decide +kernel)

theorem refl316 : ∀ r ∈ rows316, ∃ q ∈ rows3185, MirrorRow r q :=
  reflectRow_reached rows316 rows3185 (by decide +kernel)

theorem refl317 : ∀ r ∈ rows317, ∃ q ∈ rows3184, MirrorRow r q :=
  reflectRow_reached rows317 rows3184 (by decide +kernel)

theorem refl318 : ∀ r ∈ rows318, ∃ q ∈ rows3183, MirrorRow r q :=
  reflectRow_reached rows318 rows3183 (by decide +kernel)

theorem refl319 : ∀ r ∈ rows319, ∃ q ∈ rows3182, MirrorRow r q :=
  reflectRow_reached rows319 rows3182 (by decide +kernel)

theorem refl320 : ∀ r ∈ rows320, ∃ q ∈ rows3181, MirrorRow r q :=
  reflectRow_reached rows320 rows3181 (by decide +kernel)

theorem refl321 : ∀ r ∈ rows321, ∃ q ∈ rows3180, MirrorRow r q :=
  reflectRow_reached rows321 rows3180 (by decide +kernel)

theorem refl322 : ∀ r ∈ rows322, ∃ q ∈ rows3179, MirrorRow r q :=
  reflectRow_reached rows322 rows3179 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair307 : RangePair 307 308 :=
  onePair 307 (pair_covered ret_all_complete scope ranks307 linked (by decide +kernel) 307 22 (by decide)
    rows307 rows3194 actual307 actual3194 refl307 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check307))

private theorem pair308 : RangePair 308 309 :=
  onePair 308 (pair_covered ret_all_complete scope ranks308 linked (by decide +kernel) 308 22 (by decide)
    rows308 rows3193 actual308 actual3193 refl308 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check308))

private theorem pair309 : RangePair 309 310 :=
  onePair 309 (pair_covered ret_all_complete scope ranks309 linked (by decide +kernel) 309 22 (by decide)
    rows309 rows3192 actual309 actual3192 refl309 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check309))

private theorem pair310 : RangePair 310 311 :=
  onePair 310 (pair_covered ret_all_complete scope ranks310 linked (by decide +kernel) 310 22 (by decide)
    rows310 rows3191 actual310 actual3191 refl310 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check310))

private theorem pair311 : RangePair 311 312 :=
  onePair 311 (pair_covered ret_all_complete scope ranks311 linked (by decide +kernel) 311 22 (by decide)
    rows311 rows3190 actual311 actual3190 refl311 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check311))

private theorem pair312 : RangePair 312 313 :=
  onePair 312 (pair_covered ret_all_complete scope ranks312 linked (by decide +kernel) 312 22 (by decide)
    rows312 rows3189 actual312 actual3189 refl312 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check312))

private theorem pair313 : RangePair 313 314 :=
  onePair 313 (pair_covered ret_all_complete scope ranks313 linked (by decide +kernel) 313 22 (by decide)
    rows313 rows3188 actual313 actual3188 refl313 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check313))

private theorem pair314 : RangePair 314 315 :=
  onePair 314 (pair_covered ret_all_complete scope ranks314 linked (by decide +kernel) 314 22 (by decide)
    rows314 rows3187 actual314 actual3187 refl314 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check314))

private theorem pair315 : RangePair 315 316 :=
  onePair 315 (pair_covered ret_all_complete scope ranks315 linked (by decide +kernel) 315 22 (by decide)
    rows315 rows3186 actual315 actual3186 refl315 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check315))

private theorem pair316 : RangePair 316 317 :=
  onePair 316 (pair_covered ret_all_complete scope ranks316 linked (by decide +kernel) 316 22 (by decide)
    rows316 rows3185 actual316 actual3185 refl316 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check316))

private theorem pair317 : RangePair 317 318 :=
  onePair 317 (pair_covered ret_all_complete scope ranks317 linked (by decide +kernel) 317 22 (by decide)
    rows317 rows3184 actual317 actual3184 refl317 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check317))

private theorem pair318 : RangePair 318 319 :=
  onePair 318 (pair_covered ret_all_complete scope ranks318 linked (by decide +kernel) 318 22 (by decide)
    rows318 rows3183 actual318 actual3183 refl318 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check318))

private theorem pair319 : RangePair 319 320 :=
  onePair 319 (pair_covered ret_all_complete scope ranks319 linked (by decide +kernel) 319 22 (by decide)
    rows319 rows3182 actual319 actual3182 refl319 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check319))

private theorem pair320 : RangePair 320 321 :=
  onePair 320 (pair_covered ret_all_complete scope ranks320 linked (by decide +kernel) 320 22 (by decide)
    rows320 rows3181 actual320 actual3181 refl320 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check320))

private theorem pair321 : RangePair 321 322 :=
  onePair 321 (pair_covered ret_all_complete scope ranks321 linked (by decide +kernel) 321 22 (by decide)
    rows321 rows3180 actual321 actual3180 refl321 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check321))

private theorem pair322 : RangePair 322 323 :=
  onePair 322 (pair_covered ret_all_complete scope ranks322 linked (by decide +kernel) 322 22 (by decide)
    rows322 rows3179 actual322 actual3179 refl322 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check322))

theorem complete : RangePair 307 323 := 
  (joinPair (joinPair (joinPair (joinPair pair307 pair308) (joinPair pair309 pair310)) (joinPair (joinPair pair311 pair312) (joinPair pair313 pair314))) (joinPair (joinPair (joinPair pair315 pair316) (joinPair pair317 pair318)) (joinPair (joinPair pair319 pair320) (joinPair pair321 pair322))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0307_0323
