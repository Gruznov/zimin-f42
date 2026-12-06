import Zimin.F42.BlockCatalogue.UpperBlocks.B0323_0339.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0323_0339
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk6784 {r : LabelGraph.Row} (h : r ∈ r006784) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk6912 {r : LabelGraph.Row} (h : r ∈ r006912) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7040 {r : LabelGraph.Row} (h : r ∈ r007040) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk48640 {r : LabelGraph.Row} (h : r ∈ r048640) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48768 {r : LabelGraph.Row} (h : r ∈ r048768) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48896 {r : LabelGraph.Row} (h : r ∈ r048896) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src323 : rows323 = (r006784.drop 19).take 25 := by decide +kernel
theorem actual323 (r : LabelGraph.Row) (hr : r ∈ rows323) : r ∈ blockRows := by
  rw [src323] at hr
  exact chunk6784 (mem_slice rfl hr)

private theorem src324 : rows324 = (r006784.drop 44).take 25 := by decide +kernel
theorem actual324 (r : LabelGraph.Row) (hr : r ∈ rows324) : r ∈ blockRows := by
  rw [src324] at hr
  exact chunk6784 (mem_slice rfl hr)

private theorem src325 : rows325 = (r006784.drop 69).take 25 := by decide +kernel
theorem actual325 (r : LabelGraph.Row) (hr : r ∈ rows325) : r ∈ blockRows := by
  rw [src325] at hr
  exact chunk6784 (mem_slice rfl hr)

private theorem src326 : rows326 = (r006784.drop 94).take 17 := by decide +kernel
theorem actual326 (r : LabelGraph.Row) (hr : r ∈ rows326) : r ∈ blockRows := by
  rw [src326] at hr
  exact chunk6784 (mem_slice rfl hr)

private theorem src327 : rows327 = (r006784.drop 111).take 17 ++ (r006912.drop 0).take 8 := by decide +kernel
theorem actual327 (r : LabelGraph.Row) (hr : r ∈ rows327) : r ∈ blockRows := by
  rw [src327] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6784 (mem_slice rfl h)) (fun h => chunk6912 (mem_slice rfl h))

private theorem src328 : rows328 = (r006912.drop 8).take 25 := by decide +kernel
theorem actual328 (r : LabelGraph.Row) (hr : r ∈ rows328) : r ∈ blockRows := by
  rw [src328] at hr
  exact chunk6912 (mem_slice rfl hr)

private theorem src329 : rows329 = (r006912.drop 33).take 17 := by decide +kernel
theorem actual329 (r : LabelGraph.Row) (hr : r ∈ rows329) : r ∈ blockRows := by
  rw [src329] at hr
  exact chunk6912 (mem_slice rfl hr)

private theorem src330 : rows330 = (r006912.drop 50).take 17 := by decide +kernel
theorem actual330 (r : LabelGraph.Row) (hr : r ∈ rows330) : r ∈ blockRows := by
  rw [src330] at hr
  exact chunk6912 (mem_slice rfl hr)

private theorem src331 : rows331 = (r006912.drop 67).take 17 := by decide +kernel
theorem actual331 (r : LabelGraph.Row) (hr : r ∈ rows331) : r ∈ blockRows := by
  rw [src331] at hr
  exact chunk6912 (mem_slice rfl hr)

private theorem src332 : rows332 = (r006912.drop 84).take 25 := by decide +kernel
theorem actual332 (r : LabelGraph.Row) (hr : r ∈ rows332) : r ∈ blockRows := by
  rw [src332] at hr
  exact chunk6912 (mem_slice rfl hr)

private theorem src333 : rows333 = (r006912.drop 109).take 19 ++ (r007040.drop 0).take 6 := by decide +kernel
theorem actual333 (r : LabelGraph.Row) (hr : r ∈ rows333) : r ∈ blockRows := by
  rw [src333] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk6912 (mem_slice rfl h)) (fun h => chunk7040 (mem_slice rfl h))

private theorem src334 : rows334 = (r007040.drop 6).take 17 := by decide +kernel
theorem actual334 (r : LabelGraph.Row) (hr : r ∈ rows334) : r ∈ blockRows := by
  rw [src334] at hr
  exact chunk7040 (mem_slice rfl hr)

private theorem src335 : rows335 = (r007040.drop 23).take 25 := by decide +kernel
theorem actual335 (r : LabelGraph.Row) (hr : r ∈ rows335) : r ∈ blockRows := by
  rw [src335] at hr
  exact chunk7040 (mem_slice rfl hr)

private theorem src336 : rows336 = (r007040.drop 48).take 17 := by decide +kernel
theorem actual336 (r : LabelGraph.Row) (hr : r ∈ rows336) : r ∈ blockRows := by
  rw [src336] at hr
  exact chunk7040 (mem_slice rfl hr)

private theorem src337 : rows337 = (r007040.drop 65).take 17 := by decide +kernel
theorem actual337 (r : LabelGraph.Row) (hr : r ∈ rows337) : r ∈ blockRows := by
  rw [src337] at hr
  exact chunk7040 (mem_slice rfl hr)

private theorem src338 : rows338 = (r007040.drop 82).take 17 := by decide +kernel
theorem actual338 (r : LabelGraph.Row) (hr : r ∈ rows338) : r ∈ blockRows := by
  rw [src338] at hr
  exact chunk7040 (mem_slice rfl hr)

private theorem src3163 : rows3163 = (r048640.drop 35).take 17 := by decide +kernel
theorem actual3163 (r : LabelGraph.Row) (hr : r ∈ rows3163) : r ∈ blockRows := by
  rw [src3163] at hr
  exact chunk48640 (mem_slice rfl hr)

private theorem src3164 : rows3164 = (r048640.drop 52).take 17 := by decide +kernel
theorem actual3164 (r : LabelGraph.Row) (hr : r ∈ rows3164) : r ∈ blockRows := by
  rw [src3164] at hr
  exact chunk48640 (mem_slice rfl hr)

private theorem src3165 : rows3165 = (r048640.drop 69).take 17 := by decide +kernel
theorem actual3165 (r : LabelGraph.Row) (hr : r ∈ rows3165) : r ∈ blockRows := by
  rw [src3165] at hr
  exact chunk48640 (mem_slice rfl hr)

private theorem src3166 : rows3166 = (r048640.drop 86).take 25 := by decide +kernel
theorem actual3166 (r : LabelGraph.Row) (hr : r ∈ rows3166) : r ∈ blockRows := by
  rw [src3166] at hr
  exact chunk48640 (mem_slice rfl hr)

private theorem src3167 : rows3167 = (r048640.drop 111).take 17 := by decide +kernel
theorem actual3167 (r : LabelGraph.Row) (hr : r ∈ rows3167) : r ∈ blockRows := by
  rw [src3167] at hr
  exact chunk48640 (mem_slice rfl hr)

private theorem src3168 : rows3168 = (r048768.drop 0).take 25 := by decide +kernel
theorem actual3168 (r : LabelGraph.Row) (hr : r ∈ rows3168) : r ∈ blockRows := by
  rw [src3168] at hr
  exact chunk48768 (mem_slice rfl hr)

private theorem src3169 : rows3169 = (r048768.drop 25).take 25 := by decide +kernel
theorem actual3169 (r : LabelGraph.Row) (hr : r ∈ rows3169) : r ∈ blockRows := by
  rw [src3169] at hr
  exact chunk48768 (mem_slice rfl hr)

private theorem src3170 : rows3170 = (r048768.drop 50).take 17 := by decide +kernel
theorem actual3170 (r : LabelGraph.Row) (hr : r ∈ rows3170) : r ∈ blockRows := by
  rw [src3170] at hr
  exact chunk48768 (mem_slice rfl hr)

private theorem src3171 : rows3171 = (r048768.drop 67).take 17 := by decide +kernel
theorem actual3171 (r : LabelGraph.Row) (hr : r ∈ rows3171) : r ∈ blockRows := by
  rw [src3171] at hr
  exact chunk48768 (mem_slice rfl hr)

private theorem src3172 : rows3172 = (r048768.drop 84).take 17 := by decide +kernel
theorem actual3172 (r : LabelGraph.Row) (hr : r ∈ rows3172) : r ∈ blockRows := by
  rw [src3172] at hr
  exact chunk48768 (mem_slice rfl hr)

private theorem src3173 : rows3173 = (r048768.drop 101).take 25 := by decide +kernel
theorem actual3173 (r : LabelGraph.Row) (hr : r ∈ rows3173) : r ∈ blockRows := by
  rw [src3173] at hr
  exact chunk48768 (mem_slice rfl hr)

private theorem src3174 : rows3174 = (r048768.drop 126).take 2 ++ (r048896.drop 0).take 23 := by decide +kernel
theorem actual3174 (r : LabelGraph.Row) (hr : r ∈ rows3174) : r ∈ blockRows := by
  rw [src3174] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk48768 (mem_slice rfl h)) (fun h => chunk48896 (mem_slice rfl h))

private theorem src3175 : rows3175 = (r048896.drop 23).take 17 := by decide +kernel
theorem actual3175 (r : LabelGraph.Row) (hr : r ∈ rows3175) : r ∈ blockRows := by
  rw [src3175] at hr
  exact chunk48896 (mem_slice rfl hr)

private theorem src3176 : rows3176 = (r048896.drop 40).take 25 := by decide +kernel
theorem actual3176 (r : LabelGraph.Row) (hr : r ∈ rows3176) : r ∈ blockRows := by
  rw [src3176] at hr
  exact chunk48896 (mem_slice rfl hr)

private theorem src3177 : rows3177 = (r048896.drop 65).take 25 := by decide +kernel
theorem actual3177 (r : LabelGraph.Row) (hr : r ∈ rows3177) : r ∈ blockRows := by
  rw [src3177] at hr
  exact chunk48896 (mem_slice rfl hr)

private theorem src3178 : rows3178 = (r048896.drop 90).take 25 := by decide +kernel
theorem actual3178 (r : LabelGraph.Row) (hr : r ∈ rows3178) : r ∈ blockRows := by
  rw [src3178] at hr
  exact chunk48896 (mem_slice rfl hr)

theorem refl323 : ∀ r ∈ rows323, ∃ q ∈ rows3178, MirrorRow r q :=
  reflectRow_reached rows323 rows3178 (by decide +kernel)

theorem refl324 : ∀ r ∈ rows324, ∃ q ∈ rows3177, MirrorRow r q :=
  reflectRow_reached rows324 rows3177 (by decide +kernel)

theorem refl325 : ∀ r ∈ rows325, ∃ q ∈ rows3176, MirrorRow r q :=
  reflectRow_reached rows325 rows3176 (by decide +kernel)

theorem refl326 : ∀ r ∈ rows326, ∃ q ∈ rows3175, MirrorRow r q :=
  reflectRow_reached rows326 rows3175 (by decide +kernel)

theorem refl327 : ∀ r ∈ rows327, ∃ q ∈ rows3174, MirrorRow r q :=
  reflectRow_reached rows327 rows3174 (by decide +kernel)

theorem refl328 : ∀ r ∈ rows328, ∃ q ∈ rows3173, MirrorRow r q :=
  reflectRow_reached rows328 rows3173 (by decide +kernel)

theorem refl329 : ∀ r ∈ rows329, ∃ q ∈ rows3172, MirrorRow r q :=
  reflectRow_reached rows329 rows3172 (by decide +kernel)

theorem refl330 : ∀ r ∈ rows330, ∃ q ∈ rows3171, MirrorRow r q :=
  reflectRow_reached rows330 rows3171 (by decide +kernel)

theorem refl331 : ∀ r ∈ rows331, ∃ q ∈ rows3170, MirrorRow r q :=
  reflectRow_reached rows331 rows3170 (by decide +kernel)

theorem refl332 : ∀ r ∈ rows332, ∃ q ∈ rows3169, MirrorRow r q :=
  reflectRow_reached rows332 rows3169 (by decide +kernel)

theorem refl333 : ∀ r ∈ rows333, ∃ q ∈ rows3168, MirrorRow r q :=
  reflectRow_reached rows333 rows3168 (by decide +kernel)

theorem refl334 : ∀ r ∈ rows334, ∃ q ∈ rows3167, MirrorRow r q :=
  reflectRow_reached rows334 rows3167 (by decide +kernel)

theorem refl335 : ∀ r ∈ rows335, ∃ q ∈ rows3166, MirrorRow r q :=
  reflectRow_reached rows335 rows3166 (by decide +kernel)

theorem refl336 : ∀ r ∈ rows336, ∃ q ∈ rows3165, MirrorRow r q :=
  reflectRow_reached rows336 rows3165 (by decide +kernel)

theorem refl337 : ∀ r ∈ rows337, ∃ q ∈ rows3164, MirrorRow r q :=
  reflectRow_reached rows337 rows3164 (by decide +kernel)

theorem refl338 : ∀ r ∈ rows338, ∃ q ∈ rows3163, MirrorRow r q :=
  reflectRow_reached rows338 rows3163 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair323 : RangePair 323 324 :=
  onePair 323 (pair_covered ret_all_complete scope ranks323 linked (by decide +kernel) 323 22 (by decide)
    rows323 rows3178 actual323 actual3178 refl323 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check323))

private theorem pair324 : RangePair 324 325 :=
  onePair 324 (pair_covered ret_all_complete scope ranks324 linked (by decide +kernel) 324 22 (by decide)
    rows324 rows3177 actual324 actual3177 refl324 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check324))

private theorem pair325 : RangePair 325 326 :=
  onePair 325 (pair_covered ret_all_complete scope ranks325 linked (by decide +kernel) 325 22 (by decide)
    rows325 rows3176 actual325 actual3176 refl325 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check325))

private theorem pair326 : RangePair 326 327 :=
  onePair 326 (pair_covered ret_all_complete scope ranks326 linked (by decide +kernel) 326 22 (by decide)
    rows326 rows3175 actual326 actual3175 refl326 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check326))

private theorem pair327 : RangePair 327 328 :=
  onePair 327 (pair_covered ret_all_complete scope ranks327 linked (by decide +kernel) 327 22 (by decide)
    rows327 rows3174 actual327 actual3174 refl327 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check327))

private theorem pair328 : RangePair 328 329 :=
  onePair 328 (pair_covered ret_all_complete scope ranks328 linked (by decide +kernel) 328 22 (by decide)
    rows328 rows3173 actual328 actual3173 refl328 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check328))

private theorem pair329 : RangePair 329 330 :=
  onePair 329 (pair_covered ret_all_complete scope ranks329 linked (by decide +kernel) 329 22 (by decide)
    rows329 rows3172 actual329 actual3172 refl329 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check329))

private theorem pair330 : RangePair 330 331 :=
  onePair 330 (pair_covered ret_all_complete scope ranks330 linked (by decide +kernel) 330 22 (by decide)
    rows330 rows3171 actual330 actual3171 refl330 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check330))

private theorem pair331 : RangePair 331 332 :=
  onePair 331 (pair_covered ret_all_complete scope ranks331 linked (by decide +kernel) 331 22 (by decide)
    rows331 rows3170 actual331 actual3170 refl331 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check331))

private theorem pair332 : RangePair 332 333 :=
  onePair 332 (pair_covered ret_all_complete scope ranks332 linked (by decide +kernel) 332 22 (by decide)
    rows332 rows3169 actual332 actual3169 refl332 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check332))

private theorem pair333 : RangePair 333 334 :=
  onePair 333 (pair_covered ret_all_complete scope ranks333 linked (by decide +kernel) 333 22 (by decide)
    rows333 rows3168 actual333 actual3168 refl333 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check333))

private theorem pair334 : RangePair 334 335 :=
  onePair 334 (pair_covered ret_all_complete scope ranks334 linked (by decide +kernel) 334 22 (by decide)
    rows334 rows3167 actual334 actual3167 refl334 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check334))

private theorem pair335 : RangePair 335 336 :=
  onePair 335 (pair_covered ret_all_complete scope ranks335 linked (by decide +kernel) 335 22 (by decide)
    rows335 rows3166 actual335 actual3166 refl335 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check335))

private theorem pair336 : RangePair 336 337 :=
  onePair 336 (pair_covered ret_all_complete scope ranks336 linked (by decide +kernel) 336 22 (by decide)
    rows336 rows3165 actual336 actual3165 refl336 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check336))

private theorem pair337 : RangePair 337 338 :=
  onePair 337 (pair_covered ret_all_complete scope ranks337 linked (by decide +kernel) 337 22 (by decide)
    rows337 rows3164 actual337 actual3164 refl337 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check337))

private theorem pair338 : RangePair 338 339 :=
  onePair 338 (pair_covered ret_all_complete scope ranks338 linked (by decide +kernel) 338 22 (by decide)
    rows338 rows3163 actual338 actual3163 refl338 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check338))

theorem complete : RangePair 323 339 := 
  (joinPair (joinPair (joinPair (joinPair pair323 pair324) (joinPair pair325 pair326)) (joinPair (joinPair pair327 pair328) (joinPair pair329 pair330))) (joinPair (joinPair (joinPair pair331 pair332) (joinPair pair333 pair334)) (joinPair (joinPair pair335 pair336) (joinPair pair337 pair338))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0323_0339
