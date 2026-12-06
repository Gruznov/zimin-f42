import Zimin.F42.BlockCatalogue.UpperBlocks.B0339_0357.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0339_0357
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk7040 {r : LabelGraph.Row} (h : r ∈ r007040) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7168 {r : LabelGraph.Row} (h : r ∈ r007168) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7296 {r : LabelGraph.Row} (h : r ∈ r007296) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7424 {r : LabelGraph.Row} (h : r ∈ r007424) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk48256 {r : LabelGraph.Row} (h : r ∈ r048256) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48384 {r : LabelGraph.Row} (h : r ∈ r048384) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48512 {r : LabelGraph.Row} (h : r ∈ r048512) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48640 {r : LabelGraph.Row} (h : r ∈ r048640) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src339 : rows339 = (r007040.drop 99).take 25 := by decide +kernel
theorem actual339 (r : LabelGraph.Row) (hr : r ∈ rows339) : r ∈ blockRows := by
  rw [src339] at hr
  exact chunk7040 (mem_slice rfl hr)

private theorem src340 : rows340 = (r007040.drop 124).take 4 ++ (r007168.drop 0).take 21 := by decide +kernel
theorem actual340 (r : LabelGraph.Row) (hr : r ∈ rows340) : r ∈ blockRows := by
  rw [src340] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk7040 (mem_slice rfl h)) (fun h => chunk7168 (mem_slice rfl h))

private theorem src341 : rows341 = (r007168.drop 21).take 9 := by decide +kernel
theorem actual341 (r : LabelGraph.Row) (hr : r ∈ rows341) : r ∈ blockRows := by
  rw [src341] at hr
  exact chunk7168 (mem_slice rfl hr)

private theorem src342 : rows342 = (r007168.drop 30).take 17 := by decide +kernel
theorem actual342 (r : LabelGraph.Row) (hr : r ∈ rows342) : r ∈ blockRows := by
  rw [src342] at hr
  exact chunk7168 (mem_slice rfl hr)

private theorem src343 : rows343 = (r007168.drop 47).take 17 := by decide +kernel
theorem actual343 (r : LabelGraph.Row) (hr : r ∈ rows343) : r ∈ blockRows := by
  rw [src343] at hr
  exact chunk7168 (mem_slice rfl hr)

private theorem src344 : rows344 = (r007168.drop 64).take 25 := by decide +kernel
theorem actual344 (r : LabelGraph.Row) (hr : r ∈ rows344) : r ∈ blockRows := by
  rw [src344] at hr
  exact chunk7168 (mem_slice rfl hr)

private theorem src345 : rows345 = (r007168.drop 89).take 25 := by decide +kernel
theorem actual345 (r : LabelGraph.Row) (hr : r ∈ rows345) : r ∈ blockRows := by
  rw [src345] at hr
  exact chunk7168 (mem_slice rfl hr)

private theorem src346 : rows346 = (r007168.drop 114).take 14 ++ (r007296.drop 0).take 3 := by decide +kernel
theorem actual346 (r : LabelGraph.Row) (hr : r ∈ rows346) : r ∈ blockRows := by
  rw [src346] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk7168 (mem_slice rfl h)) (fun h => chunk7296 (mem_slice rfl h))

private theorem src347 : rows347 = (r007296.drop 3).take 17 := by decide +kernel
theorem actual347 (r : LabelGraph.Row) (hr : r ∈ rows347) : r ∈ blockRows := by
  rw [src347] at hr
  exact chunk7296 (mem_slice rfl hr)

private theorem src348 : rows348 = (r007296.drop 20).take 17 := by decide +kernel
theorem actual348 (r : LabelGraph.Row) (hr : r ∈ rows348) : r ∈ blockRows := by
  rw [src348] at hr
  exact chunk7296 (mem_slice rfl hr)

private theorem src349 : rows349 = (r007296.drop 37).take 25 := by decide +kernel
theorem actual349 (r : LabelGraph.Row) (hr : r ∈ rows349) : r ∈ blockRows := by
  rw [src349] at hr
  exact chunk7296 (mem_slice rfl hr)

private theorem src350 : rows350 = (r007296.drop 62).take 25 := by decide +kernel
theorem actual350 (r : LabelGraph.Row) (hr : r ∈ rows350) : r ∈ blockRows := by
  rw [src350] at hr
  exact chunk7296 (mem_slice rfl hr)

private theorem src351 : rows351 = (r007296.drop 87).take 25 := by decide +kernel
theorem actual351 (r : LabelGraph.Row) (hr : r ∈ rows351) : r ∈ blockRows := by
  rw [src351] at hr
  exact chunk7296 (mem_slice rfl hr)

private theorem src352 : rows352 = (r007296.drop 112).take 16 ++ (r007424.drop 0).take 1 := by decide +kernel
theorem actual352 (r : LabelGraph.Row) (hr : r ∈ rows352) : r ∈ blockRows := by
  rw [src352] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk7296 (mem_slice rfl h)) (fun h => chunk7424 (mem_slice rfl h))

private theorem src353 : rows353 = (r007424.drop 1).take 17 := by decide +kernel
theorem actual353 (r : LabelGraph.Row) (hr : r ∈ rows353) : r ∈ blockRows := by
  rw [src353] at hr
  exact chunk7424 (mem_slice rfl hr)

private theorem src354 : rows354 = (r007424.drop 18).take 17 := by decide +kernel
theorem actual354 (r : LabelGraph.Row) (hr : r ∈ rows354) : r ∈ blockRows := by
  rw [src354] at hr
  exact chunk7424 (mem_slice rfl hr)

private theorem src355 : rows355 = (r007424.drop 35).take 17 := by decide +kernel
theorem actual355 (r : LabelGraph.Row) (hr : r ∈ rows355) : r ∈ blockRows := by
  rw [src355] at hr
  exact chunk7424 (mem_slice rfl hr)

private theorem src356 : rows356 = (r007424.drop 52).take 25 := by decide +kernel
theorem actual356 (r : LabelGraph.Row) (hr : r ∈ rows356) : r ∈ blockRows := by
  rw [src356] at hr
  exact chunk7424 (mem_slice rfl hr)

private theorem src3145 : rows3145 = (r048256.drop 57).take 25 := by decide +kernel
theorem actual3145 (r : LabelGraph.Row) (hr : r ∈ rows3145) : r ∈ blockRows := by
  rw [src3145] at hr
  exact chunk48256 (mem_slice rfl hr)

private theorem src3146 : rows3146 = (r048256.drop 82).take 17 := by decide +kernel
theorem actual3146 (r : LabelGraph.Row) (hr : r ∈ rows3146) : r ∈ blockRows := by
  rw [src3146] at hr
  exact chunk48256 (mem_slice rfl hr)

private theorem src3147 : rows3147 = (r048256.drop 99).take 17 := by decide +kernel
theorem actual3147 (r : LabelGraph.Row) (hr : r ∈ rows3147) : r ∈ blockRows := by
  rw [src3147] at hr
  exact chunk48256 (mem_slice rfl hr)

private theorem src3148 : rows3148 = (r048256.drop 116).take 12 ++ (r048384.drop 0).take 5 := by decide +kernel
theorem actual3148 (r : LabelGraph.Row) (hr : r ∈ rows3148) : r ∈ blockRows := by
  rw [src3148] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk48256 (mem_slice rfl h)) (fun h => chunk48384 (mem_slice rfl h))

private theorem src3149 : rows3149 = (r048384.drop 5).take 17 := by decide +kernel
theorem actual3149 (r : LabelGraph.Row) (hr : r ∈ rows3149) : r ∈ blockRows := by
  rw [src3149] at hr
  exact chunk48384 (mem_slice rfl hr)

private theorem src3150 : rows3150 = (r048384.drop 22).take 25 := by decide +kernel
theorem actual3150 (r : LabelGraph.Row) (hr : r ∈ rows3150) : r ∈ blockRows := by
  rw [src3150] at hr
  exact chunk48384 (mem_slice rfl hr)

private theorem src3151 : rows3151 = (r048384.drop 47).take 25 := by decide +kernel
theorem actual3151 (r : LabelGraph.Row) (hr : r ∈ rows3151) : r ∈ blockRows := by
  rw [src3151] at hr
  exact chunk48384 (mem_slice rfl hr)

private theorem src3152 : rows3152 = (r048384.drop 72).take 25 := by decide +kernel
theorem actual3152 (r : LabelGraph.Row) (hr : r ∈ rows3152) : r ∈ blockRows := by
  rw [src3152] at hr
  exact chunk48384 (mem_slice rfl hr)

private theorem src3153 : rows3153 = (r048384.drop 97).take 17 := by decide +kernel
theorem actual3153 (r : LabelGraph.Row) (hr : r ∈ rows3153) : r ∈ blockRows := by
  rw [src3153] at hr
  exact chunk48384 (mem_slice rfl hr)

private theorem src3154 : rows3154 = (r048384.drop 114).take 14 ++ (r048512.drop 0).take 3 := by decide +kernel
theorem actual3154 (r : LabelGraph.Row) (hr : r ∈ rows3154) : r ∈ blockRows := by
  rw [src3154] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk48384 (mem_slice rfl h)) (fun h => chunk48512 (mem_slice rfl h))

private theorem src3155 : rows3155 = (r048512.drop 3).take 17 := by decide +kernel
theorem actual3155 (r : LabelGraph.Row) (hr : r ∈ rows3155) : r ∈ blockRows := by
  rw [src3155] at hr
  exact chunk48512 (mem_slice rfl hr)

private theorem src3156 : rows3156 = (r048512.drop 20).take 25 := by decide +kernel
theorem actual3156 (r : LabelGraph.Row) (hr : r ∈ rows3156) : r ∈ blockRows := by
  rw [src3156] at hr
  exact chunk48512 (mem_slice rfl hr)

private theorem src3157 : rows3157 = (r048512.drop 45).take 25 := by decide +kernel
theorem actual3157 (r : LabelGraph.Row) (hr : r ∈ rows3157) : r ∈ blockRows := by
  rw [src3157] at hr
  exact chunk48512 (mem_slice rfl hr)

private theorem src3158 : rows3158 = (r048512.drop 70).take 17 := by decide +kernel
theorem actual3158 (r : LabelGraph.Row) (hr : r ∈ rows3158) : r ∈ blockRows := by
  rw [src3158] at hr
  exact chunk48512 (mem_slice rfl hr)

private theorem src3159 : rows3159 = (r048512.drop 87).take 17 := by decide +kernel
theorem actual3159 (r : LabelGraph.Row) (hr : r ∈ rows3159) : r ∈ blockRows := by
  rw [src3159] at hr
  exact chunk48512 (mem_slice rfl hr)

private theorem src3160 : rows3160 = (r048512.drop 104).take 9 := by decide +kernel
theorem actual3160 (r : LabelGraph.Row) (hr : r ∈ rows3160) : r ∈ blockRows := by
  rw [src3160] at hr
  exact chunk48512 (mem_slice rfl hr)

private theorem src3161 : rows3161 = (r048512.drop 113).take 15 ++ (r048640.drop 0).take 10 := by decide +kernel
theorem actual3161 (r : LabelGraph.Row) (hr : r ∈ rows3161) : r ∈ blockRows := by
  rw [src3161] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk48512 (mem_slice rfl h)) (fun h => chunk48640 (mem_slice rfl h))

private theorem src3162 : rows3162 = (r048640.drop 10).take 25 := by decide +kernel
theorem actual3162 (r : LabelGraph.Row) (hr : r ∈ rows3162) : r ∈ blockRows := by
  rw [src3162] at hr
  exact chunk48640 (mem_slice rfl hr)

theorem refl339 : ∀ r ∈ rows339, ∃ q ∈ rows3162, MirrorRow r q :=
  reflectRow_reached rows339 rows3162 (by decide +kernel)

theorem refl340 : ∀ r ∈ rows340, ∃ q ∈ rows3161, MirrorRow r q :=
  reflectRow_reached rows340 rows3161 (by decide +kernel)

theorem refl341 : ∀ r ∈ rows341, ∃ q ∈ rows3160, MirrorRow r q :=
  reflectRow_reached rows341 rows3160 (by decide +kernel)

theorem refl342 : ∀ r ∈ rows342, ∃ q ∈ rows3159, MirrorRow r q :=
  reflectRow_reached rows342 rows3159 (by decide +kernel)

theorem refl343 : ∀ r ∈ rows343, ∃ q ∈ rows3158, MirrorRow r q :=
  reflectRow_reached rows343 rows3158 (by decide +kernel)

theorem refl344 : ∀ r ∈ rows344, ∃ q ∈ rows3157, MirrorRow r q :=
  reflectRow_reached rows344 rows3157 (by decide +kernel)

theorem refl345 : ∀ r ∈ rows345, ∃ q ∈ rows3156, MirrorRow r q :=
  reflectRow_reached rows345 rows3156 (by decide +kernel)

theorem refl346 : ∀ r ∈ rows346, ∃ q ∈ rows3155, MirrorRow r q :=
  reflectRow_reached rows346 rows3155 (by decide +kernel)

theorem refl347 : ∀ r ∈ rows347, ∃ q ∈ rows3154, MirrorRow r q :=
  reflectRow_reached rows347 rows3154 (by decide +kernel)

theorem refl348 : ∀ r ∈ rows348, ∃ q ∈ rows3153, MirrorRow r q :=
  reflectRow_reached rows348 rows3153 (by decide +kernel)

theorem refl349 : ∀ r ∈ rows349, ∃ q ∈ rows3152, MirrorRow r q :=
  reflectRow_reached rows349 rows3152 (by decide +kernel)

theorem refl350 : ∀ r ∈ rows350, ∃ q ∈ rows3151, MirrorRow r q :=
  reflectRow_reached rows350 rows3151 (by decide +kernel)

theorem refl351 : ∀ r ∈ rows351, ∃ q ∈ rows3150, MirrorRow r q :=
  reflectRow_reached rows351 rows3150 (by decide +kernel)

theorem refl352 : ∀ r ∈ rows352, ∃ q ∈ rows3149, MirrorRow r q :=
  reflectRow_reached rows352 rows3149 (by decide +kernel)

theorem refl353 : ∀ r ∈ rows353, ∃ q ∈ rows3148, MirrorRow r q :=
  reflectRow_reached rows353 rows3148 (by decide +kernel)

theorem refl354 : ∀ r ∈ rows354, ∃ q ∈ rows3147, MirrorRow r q :=
  reflectRow_reached rows354 rows3147 (by decide +kernel)

theorem refl355 : ∀ r ∈ rows355, ∃ q ∈ rows3146, MirrorRow r q :=
  reflectRow_reached rows355 rows3146 (by decide +kernel)

theorem refl356 : ∀ r ∈ rows356, ∃ q ∈ rows3145, MirrorRow r q :=
  reflectRow_reached rows356 rows3145 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair339 : RangePair 339 340 :=
  onePair 339 (pair_covered ret_all_complete scope ranks339 linked (by decide +kernel) 339 22 (by decide)
    rows339 rows3162 actual339 actual3162 refl339 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check339))

private theorem pair340 : RangePair 340 341 :=
  onePair 340 (pair_covered ret_all_complete scope ranks340 linked (by decide +kernel) 340 22 (by decide)
    rows340 rows3161 actual340 actual3161 refl340 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check340))

private theorem pair341 : RangePair 341 342 :=
  onePair 341 (pair_covered ret_all_complete scope ranks341 linked (by decide +kernel) 341 22 (by decide)
    rows341 rows3160 actual341 actual3160 refl341 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check341))

private theorem pair342 : RangePair 342 343 :=
  onePair 342 (pair_covered ret_all_complete scope ranks342 linked (by decide +kernel) 342 22 (by decide)
    rows342 rows3159 actual342 actual3159 refl342 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check342))

private theorem pair343 : RangePair 343 344 :=
  onePair 343 (pair_covered ret_all_complete scope ranks343 linked (by decide +kernel) 343 22 (by decide)
    rows343 rows3158 actual343 actual3158 refl343 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check343))

private theorem pair344 : RangePair 344 345 :=
  onePair 344 (pair_covered ret_all_complete scope ranks344 linked (by decide +kernel) 344 22 (by decide)
    rows344 rows3157 actual344 actual3157 refl344 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check344))

private theorem pair345 : RangePair 345 346 :=
  onePair 345 (pair_covered ret_all_complete scope ranks345 linked (by decide +kernel) 345 22 (by decide)
    rows345 rows3156 actual345 actual3156 refl345 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check345))

private theorem pair346 : RangePair 346 347 :=
  onePair 346 (pair_covered ret_all_complete scope ranks346 linked (by decide +kernel) 346 22 (by decide)
    rows346 rows3155 actual346 actual3155 refl346 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check346))

private theorem pair347 : RangePair 347 348 :=
  onePair 347 (pair_covered ret_all_complete scope ranks347 linked (by decide +kernel) 347 22 (by decide)
    rows347 rows3154 actual347 actual3154 refl347 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check347))

private theorem pair348 : RangePair 348 349 :=
  onePair 348 (pair_covered ret_all_complete scope ranks348 linked (by decide +kernel) 348 22 (by decide)
    rows348 rows3153 actual348 actual3153 refl348 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check348))

private theorem pair349 : RangePair 349 350 :=
  onePair 349 (pair_covered ret_all_complete scope ranks349 linked (by decide +kernel) 349 22 (by decide)
    rows349 rows3152 actual349 actual3152 refl349 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check349))

private theorem pair350 : RangePair 350 351 :=
  onePair 350 (pair_covered ret_all_complete scope ranks350 linked (by decide +kernel) 350 22 (by decide)
    rows350 rows3151 actual350 actual3151 refl350 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check350))

private theorem pair351 : RangePair 351 352 :=
  onePair 351 (pair_covered ret_all_complete scope ranks351 linked (by decide +kernel) 351 22 (by decide)
    rows351 rows3150 actual351 actual3150 refl351 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check351))

private theorem pair352 : RangePair 352 353 :=
  onePair 352 (pair_covered ret_all_complete scope ranks352 linked (by decide +kernel) 352 22 (by decide)
    rows352 rows3149 actual352 actual3149 refl352 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check352))

private theorem pair353 : RangePair 353 354 :=
  onePair 353 (pair_covered ret_all_complete scope ranks353 linked (by decide +kernel) 353 22 (by decide)
    rows353 rows3148 actual353 actual3148 refl353 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check353))

private theorem pair354 : RangePair 354 355 :=
  onePair 354 (pair_covered ret_all_complete scope ranks354 linked (by decide +kernel) 354 22 (by decide)
    rows354 rows3147 actual354 actual3147 refl354 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check354))

private theorem pair355 : RangePair 355 356 :=
  onePair 355 (pair_covered ret_all_complete scope ranks355 linked (by decide +kernel) 355 22 (by decide)
    rows355 rows3146 actual355 actual3146 refl355 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check355))

private theorem pair356 : RangePair 356 357 :=
  onePair 356 (pair_covered ret_all_complete scope ranks356 linked (by decide +kernel) 356 22 (by decide)
    rows356 rows3145 actual356 actual3145 refl356 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check356))

theorem complete : RangePair 339 357 := 
  (joinPair (joinPair (joinPair (joinPair pair339 pair340) (joinPair pair341 pair342)) (joinPair (joinPair pair343 pair344) (joinPair pair345 (joinPair pair346 pair347)))) (joinPair (joinPair (joinPair pair348 pair349) (joinPair pair350 pair351)) (joinPair (joinPair pair352 pair353) (joinPair pair354 (joinPair pair355 pair356)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0339_0357
