import Zimin.F42.BlockCatalogue.UpperBlocks.B0016_0038.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0016_0038
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk256 {r : LabelGraph.Row} (h : r ∈ r000256) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk384 {r : LabelGraph.Row} (h : r ∈ r000384) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk512 {r : LabelGraph.Row} (h : r ∈ r000512) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk640 {r : LabelGraph.Row} (h : r ∈ r000640) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk55040 {r : LabelGraph.Row} (h : r ∈ r055040) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk55168 {r : LabelGraph.Row} (h : r ∈ r055168) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk55296 {r : LabelGraph.Row} (h : r ∈ r055296) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk55424 {r : LabelGraph.Row} (h : r ∈ r055424) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src16 : rows16 = (r000256.drop 64).take 17 := by decide +kernel
theorem actual16 (r : LabelGraph.Row) (hr : r ∈ rows16) : r ∈ blockRows := by
  rw [src16] at hr
  exact chunk256 (mem_slice rfl hr)

private theorem src17 : rows17 = (r000256.drop 81).take 25 := by decide +kernel
theorem actual17 (r : LabelGraph.Row) (hr : r ∈ rows17) : r ∈ blockRows := by
  rw [src17] at hr
  exact chunk256 (mem_slice rfl hr)

private theorem src18 : rows18 = (r000256.drop 106).take 22 ++ (r000384.drop 0).take 3 := by decide +kernel
theorem actual18 (r : LabelGraph.Row) (hr : r ∈ rows18) : r ∈ blockRows := by
  rw [src18] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk256 (mem_slice rfl h)) (fun h => chunk384 (mem_slice rfl h))

private theorem src19 : rows19 = (r000384.drop 3).take 17 := by decide +kernel
theorem actual19 (r : LabelGraph.Row) (hr : r ∈ rows19) : r ∈ blockRows := by
  rw [src19] at hr
  exact chunk384 (mem_slice rfl hr)

private theorem src20 : rows20 = (r000384.drop 20).take 25 := by decide +kernel
theorem actual20 (r : LabelGraph.Row) (hr : r ∈ rows20) : r ∈ blockRows := by
  rw [src20] at hr
  exact chunk384 (mem_slice rfl hr)

private theorem src21 : rows21 = (r000384.drop 45).take 25 := by decide +kernel
theorem actual21 (r : LabelGraph.Row) (hr : r ∈ rows21) : r ∈ blockRows := by
  rw [src21] at hr
  exact chunk384 (mem_slice rfl hr)

private theorem src22 : rows22 = (r000384.drop 70).take 17 := by decide +kernel
theorem actual22 (r : LabelGraph.Row) (hr : r ∈ rows22) : r ∈ blockRows := by
  rw [src22] at hr
  exact chunk384 (mem_slice rfl hr)

private theorem src23 : rows23 = (r000384.drop 87).take 25 := by decide +kernel
theorem actual23 (r : LabelGraph.Row) (hr : r ∈ rows23) : r ∈ blockRows := by
  rw [src23] at hr
  exact chunk384 (mem_slice rfl hr)

private theorem src24 : rows24 = (r000384.drop 112).take 16 ++ (r000512.drop 0).take 9 := by decide +kernel
theorem actual24 (r : LabelGraph.Row) (hr : r ∈ rows24) : r ∈ blockRows := by
  rw [src24] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk384 (mem_slice rfl h)) (fun h => chunk512 (mem_slice rfl h))

private theorem src25 : rows25 = (r000512.drop 9).take 17 := by decide +kernel
theorem actual25 (r : LabelGraph.Row) (hr : r ∈ rows25) : r ∈ blockRows := by
  rw [src25] at hr
  exact chunk512 (mem_slice rfl hr)

private theorem src26 : rows26 = (r000512.drop 26).take 17 := by decide +kernel
theorem actual26 (r : LabelGraph.Row) (hr : r ∈ rows26) : r ∈ blockRows := by
  rw [src26] at hr
  exact chunk512 (mem_slice rfl hr)

private theorem src27 : rows27 = (r000512.drop 43).take 17 := by decide +kernel
theorem actual27 (r : LabelGraph.Row) (hr : r ∈ rows27) : r ∈ blockRows := by
  rw [src27] at hr
  exact chunk512 (mem_slice rfl hr)

private theorem src28 : rows28 = (r000512.drop 60).take 17 := by decide +kernel
theorem actual28 (r : LabelGraph.Row) (hr : r ∈ rows28) : r ∈ blockRows := by
  rw [src28] at hr
  exact chunk512 (mem_slice rfl hr)

private theorem src29 : rows29 = (r000512.drop 77).take 17 := by decide +kernel
theorem actual29 (r : LabelGraph.Row) (hr : r ∈ rows29) : r ∈ blockRows := by
  rw [src29] at hr
  exact chunk512 (mem_slice rfl hr)

private theorem src30 : rows30 = (r000512.drop 94).take 17 := by decide +kernel
theorem actual30 (r : LabelGraph.Row) (hr : r ∈ rows30) : r ∈ blockRows := by
  rw [src30] at hr
  exact chunk512 (mem_slice rfl hr)

private theorem src31 : rows31 = (r000512.drop 111).take 17 := by decide +kernel
theorem actual31 (r : LabelGraph.Row) (hr : r ∈ rows31) : r ∈ blockRows := by
  rw [src31] at hr
  exact chunk512 (mem_slice rfl hr)

private theorem src32 : rows32 = (r000640.drop 0).take 17 := by decide +kernel
theorem actual32 (r : LabelGraph.Row) (hr : r ∈ rows32) : r ∈ blockRows := by
  rw [src32] at hr
  exact chunk640 (mem_slice rfl hr)

private theorem src33 : rows33 = (r000640.drop 17).take 17 := by decide +kernel
theorem actual33 (r : LabelGraph.Row) (hr : r ∈ rows33) : r ∈ blockRows := by
  rw [src33] at hr
  exact chunk640 (mem_slice rfl hr)

private theorem src34 : rows34 = (r000640.drop 34).take 17 := by decide +kernel
theorem actual34 (r : LabelGraph.Row) (hr : r ∈ rows34) : r ∈ blockRows := by
  rw [src34] at hr
  exact chunk640 (mem_slice rfl hr)

private theorem src35 : rows35 = (r000640.drop 51).take 17 := by decide +kernel
theorem actual35 (r : LabelGraph.Row) (hr : r ∈ rows35) : r ∈ blockRows := by
  rw [src35] at hr
  exact chunk640 (mem_slice rfl hr)

private theorem src36 : rows36 = (r000640.drop 68).take 17 := by decide +kernel
theorem actual36 (r : LabelGraph.Row) (hr : r ∈ rows36) : r ∈ blockRows := by
  rw [src36] at hr
  exact chunk640 (mem_slice rfl hr)

private theorem src37 : rows37 = (r000640.drop 85).take 25 := by decide +kernel
theorem actual37 (r : LabelGraph.Row) (hr : r ∈ rows37) : r ∈ blockRows := by
  rw [src37] at hr
  exact chunk640 (mem_slice rfl hr)

private theorem src3464 : rows3464 = (r055040.drop 24).take 25 := by decide +kernel
theorem actual3464 (r : LabelGraph.Row) (hr : r ∈ rows3464) : r ∈ blockRows := by
  rw [src3464] at hr
  exact chunk55040 (mem_slice rfl hr)

private theorem src3465 : rows3465 = (r055040.drop 49).take 17 := by decide +kernel
theorem actual3465 (r : LabelGraph.Row) (hr : r ∈ rows3465) : r ∈ blockRows := by
  rw [src3465] at hr
  exact chunk55040 (mem_slice rfl hr)

private theorem src3466 : rows3466 = (r055040.drop 66).take 17 := by decide +kernel
theorem actual3466 (r : LabelGraph.Row) (hr : r ∈ rows3466) : r ∈ blockRows := by
  rw [src3466] at hr
  exact chunk55040 (mem_slice rfl hr)

private theorem src3467 : rows3467 = (r055040.drop 83).take 17 := by decide +kernel
theorem actual3467 (r : LabelGraph.Row) (hr : r ∈ rows3467) : r ∈ blockRows := by
  rw [src3467] at hr
  exact chunk55040 (mem_slice rfl hr)

private theorem src3468 : rows3468 = (r055040.drop 100).take 17 := by decide +kernel
theorem actual3468 (r : LabelGraph.Row) (hr : r ∈ rows3468) : r ∈ blockRows := by
  rw [src3468] at hr
  exact chunk55040 (mem_slice rfl hr)

private theorem src3469 : rows3469 = (r055040.drop 117).take 11 ++ (r055168.drop 0).take 6 := by decide +kernel
theorem actual3469 (r : LabelGraph.Row) (hr : r ∈ rows3469) : r ∈ blockRows := by
  rw [src3469] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk55040 (mem_slice rfl h)) (fun h => chunk55168 (mem_slice rfl h))

private theorem src3470 : rows3470 = (r055168.drop 6).take 17 := by decide +kernel
theorem actual3470 (r : LabelGraph.Row) (hr : r ∈ rows3470) : r ∈ blockRows := by
  rw [src3470] at hr
  exact chunk55168 (mem_slice rfl hr)

private theorem src3471 : rows3471 = (r055168.drop 23).take 17 := by decide +kernel
theorem actual3471 (r : LabelGraph.Row) (hr : r ∈ rows3471) : r ∈ blockRows := by
  rw [src3471] at hr
  exact chunk55168 (mem_slice rfl hr)

private theorem src3472 : rows3472 = (r055168.drop 40).take 17 := by decide +kernel
theorem actual3472 (r : LabelGraph.Row) (hr : r ∈ rows3472) : r ∈ blockRows := by
  rw [src3472] at hr
  exact chunk55168 (mem_slice rfl hr)

private theorem src3473 : rows3473 = (r055168.drop 57).take 17 := by decide +kernel
theorem actual3473 (r : LabelGraph.Row) (hr : r ∈ rows3473) : r ∈ blockRows := by
  rw [src3473] at hr
  exact chunk55168 (mem_slice rfl hr)

private theorem src3474 : rows3474 = (r055168.drop 74).take 17 := by decide +kernel
theorem actual3474 (r : LabelGraph.Row) (hr : r ∈ rows3474) : r ∈ blockRows := by
  rw [src3474] at hr
  exact chunk55168 (mem_slice rfl hr)

private theorem src3475 : rows3475 = (r055168.drop 91).take 17 := by decide +kernel
theorem actual3475 (r : LabelGraph.Row) (hr : r ∈ rows3475) : r ∈ blockRows := by
  rw [src3475] at hr
  exact chunk55168 (mem_slice rfl hr)

private theorem src3476 : rows3476 = (r055168.drop 108).take 17 := by decide +kernel
theorem actual3476 (r : LabelGraph.Row) (hr : r ∈ rows3476) : r ∈ blockRows := by
  rw [src3476] at hr
  exact chunk55168 (mem_slice rfl hr)

private theorem src3477 : rows3477 = (r055168.drop 125).take 3 ++ (r055296.drop 0).take 22 := by decide +kernel
theorem actual3477 (r : LabelGraph.Row) (hr : r ∈ rows3477) : r ∈ blockRows := by
  rw [src3477] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk55168 (mem_slice rfl h)) (fun h => chunk55296 (mem_slice rfl h))

private theorem src3478 : rows3478 = (r055296.drop 22).take 25 := by decide +kernel
theorem actual3478 (r : LabelGraph.Row) (hr : r ∈ rows3478) : r ∈ blockRows := by
  rw [src3478] at hr
  exact chunk55296 (mem_slice rfl hr)

private theorem src3479 : rows3479 = (r055296.drop 47).take 17 := by decide +kernel
theorem actual3479 (r : LabelGraph.Row) (hr : r ∈ rows3479) : r ∈ blockRows := by
  rw [src3479] at hr
  exact chunk55296 (mem_slice rfl hr)

private theorem src3480 : rows3480 = (r055296.drop 64).take 25 := by decide +kernel
theorem actual3480 (r : LabelGraph.Row) (hr : r ∈ rows3480) : r ∈ blockRows := by
  rw [src3480] at hr
  exact chunk55296 (mem_slice rfl hr)

private theorem src3481 : rows3481 = (r055296.drop 89).take 25 := by decide +kernel
theorem actual3481 (r : LabelGraph.Row) (hr : r ∈ rows3481) : r ∈ blockRows := by
  rw [src3481] at hr
  exact chunk55296 (mem_slice rfl hr)

private theorem src3482 : rows3482 = (r055296.drop 114).take 14 ++ (r055424.drop 0).take 3 := by decide +kernel
theorem actual3482 (r : LabelGraph.Row) (hr : r ∈ rows3482) : r ∈ blockRows := by
  rw [src3482] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk55296 (mem_slice rfl h)) (fun h => chunk55424 (mem_slice rfl h))

private theorem src3483 : rows3483 = (r055424.drop 3).take 25 := by decide +kernel
theorem actual3483 (r : LabelGraph.Row) (hr : r ∈ rows3483) : r ∈ blockRows := by
  rw [src3483] at hr
  exact chunk55424 (mem_slice rfl hr)

private theorem src3484 : rows3484 = (r055424.drop 28).take 25 := by decide +kernel
theorem actual3484 (r : LabelGraph.Row) (hr : r ∈ rows3484) : r ∈ blockRows := by
  rw [src3484] at hr
  exact chunk55424 (mem_slice rfl hr)

private theorem src3485 : rows3485 = (r055424.drop 53).take 17 := by decide +kernel
theorem actual3485 (r : LabelGraph.Row) (hr : r ∈ rows3485) : r ∈ blockRows := by
  rw [src3485] at hr
  exact chunk55424 (mem_slice rfl hr)

theorem refl16 : ∀ r ∈ rows16, ∃ q ∈ rows3485, MirrorRow r q :=
  reflectRow_reached rows16 rows3485 (by decide +kernel)

theorem refl17 : ∀ r ∈ rows17, ∃ q ∈ rows3484, MirrorRow r q :=
  reflectRow_reached rows17 rows3484 (by decide +kernel)

theorem refl18 : ∀ r ∈ rows18, ∃ q ∈ rows3483, MirrorRow r q :=
  reflectRow_reached rows18 rows3483 (by decide +kernel)

theorem refl19 : ∀ r ∈ rows19, ∃ q ∈ rows3482, MirrorRow r q :=
  reflectRow_reached rows19 rows3482 (by decide +kernel)

theorem refl20 : ∀ r ∈ rows20, ∃ q ∈ rows3481, MirrorRow r q :=
  reflectRow_reached rows20 rows3481 (by decide +kernel)

theorem refl21 : ∀ r ∈ rows21, ∃ q ∈ rows3480, MirrorRow r q :=
  reflectRow_reached rows21 rows3480 (by decide +kernel)

theorem refl22 : ∀ r ∈ rows22, ∃ q ∈ rows3479, MirrorRow r q :=
  reflectRow_reached rows22 rows3479 (by decide +kernel)

theorem refl23 : ∀ r ∈ rows23, ∃ q ∈ rows3478, MirrorRow r q :=
  reflectRow_reached rows23 rows3478 (by decide +kernel)

theorem refl24 : ∀ r ∈ rows24, ∃ q ∈ rows3477, MirrorRow r q :=
  reflectRow_reached rows24 rows3477 (by decide +kernel)

theorem refl25 : ∀ r ∈ rows25, ∃ q ∈ rows3476, MirrorRow r q :=
  reflectRow_reached rows25 rows3476 (by decide +kernel)

theorem refl26 : ∀ r ∈ rows26, ∃ q ∈ rows3475, MirrorRow r q :=
  reflectRow_reached rows26 rows3475 (by decide +kernel)

theorem refl27 : ∀ r ∈ rows27, ∃ q ∈ rows3474, MirrorRow r q :=
  reflectRow_reached rows27 rows3474 (by decide +kernel)

theorem refl28 : ∀ r ∈ rows28, ∃ q ∈ rows3473, MirrorRow r q :=
  reflectRow_reached rows28 rows3473 (by decide +kernel)

theorem refl29 : ∀ r ∈ rows29, ∃ q ∈ rows3472, MirrorRow r q :=
  reflectRow_reached rows29 rows3472 (by decide +kernel)

theorem refl30 : ∀ r ∈ rows30, ∃ q ∈ rows3471, MirrorRow r q :=
  reflectRow_reached rows30 rows3471 (by decide +kernel)

theorem refl31 : ∀ r ∈ rows31, ∃ q ∈ rows3470, MirrorRow r q :=
  reflectRow_reached rows31 rows3470 (by decide +kernel)

theorem refl32 : ∀ r ∈ rows32, ∃ q ∈ rows3469, MirrorRow r q :=
  reflectRow_reached rows32 rows3469 (by decide +kernel)

theorem refl33 : ∀ r ∈ rows33, ∃ q ∈ rows3468, MirrorRow r q :=
  reflectRow_reached rows33 rows3468 (by decide +kernel)

theorem refl34 : ∀ r ∈ rows34, ∃ q ∈ rows3467, MirrorRow r q :=
  reflectRow_reached rows34 rows3467 (by decide +kernel)

theorem refl35 : ∀ r ∈ rows35, ∃ q ∈ rows3466, MirrorRow r q :=
  reflectRow_reached rows35 rows3466 (by decide +kernel)

theorem refl36 : ∀ r ∈ rows36, ∃ q ∈ rows3465, MirrorRow r q :=
  reflectRow_reached rows36 rows3465 (by decide +kernel)

theorem refl37 : ∀ r ∈ rows37, ∃ q ∈ rows3464, MirrorRow r q :=
  reflectRow_reached rows37 rows3464 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair16 : RangePair 16 17 :=
  onePair 16 (pair_covered ret_all_complete scope ranks16 linked (by decide +kernel) 16 22 (by decide)
    rows16 rows3485 actual16 actual3485 refl16 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check16))

private theorem pair17 : RangePair 17 18 :=
  onePair 17 (pair_covered ret_all_complete scope ranks17 linked (by decide +kernel) 17 22 (by decide)
    rows17 rows3484 actual17 actual3484 refl17 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check17))

private theorem pair18 : RangePair 18 19 :=
  onePair 18 (pair_covered ret_all_complete scope ranks18 linked (by decide +kernel) 18 22 (by decide)
    rows18 rows3483 actual18 actual3483 refl18 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check18))

private theorem pair19 : RangePair 19 20 :=
  onePair 19 (pair_covered ret_all_complete scope ranks19 linked (by decide +kernel) 19 22 (by decide)
    rows19 rows3482 actual19 actual3482 refl19 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check19))

private theorem pair20 : RangePair 20 21 :=
  onePair 20 (pair_covered ret_all_complete scope ranks20 linked (by decide +kernel) 20 22 (by decide)
    rows20 rows3481 actual20 actual3481 refl20 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check20))

private theorem pair21 : RangePair 21 22 :=
  onePair 21 (pair_covered ret_all_complete scope ranks21 linked (by decide +kernel) 21 22 (by decide)
    rows21 rows3480 actual21 actual3480 refl21 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check21))

private theorem pair22 : RangePair 22 23 :=
  onePair 22 (pair_covered ret_all_complete scope ranks22 linked (by decide +kernel) 22 22 (by decide)
    rows22 rows3479 actual22 actual3479 refl22 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check22))

private theorem pair23 : RangePair 23 24 :=
  onePair 23 (pair_covered ret_all_complete scope ranks23 linked (by decide +kernel) 23 22 (by decide)
    rows23 rows3478 actual23 actual3478 refl23 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check23))

private theorem pair24 : RangePair 24 25 :=
  onePair 24 (pair_covered ret_all_complete scope ranks24 linked (by decide +kernel) 24 22 (by decide)
    rows24 rows3477 actual24 actual3477 refl24 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check24))

private theorem pair25 : RangePair 25 26 :=
  onePair 25 (pair_covered ret_all_complete scope ranks25 linked (by decide +kernel) 25 22 (by decide)
    rows25 rows3476 actual25 actual3476 refl25 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check25))

private theorem pair26 : RangePair 26 27 :=
  onePair 26 (pair_covered ret_all_complete scope ranks26 linked (by decide +kernel) 26 22 (by decide)
    rows26 rows3475 actual26 actual3475 refl26 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check26))

private theorem pair27 : RangePair 27 28 :=
  onePair 27 (pair_covered ret_all_complete scope ranks27 linked (by decide +kernel) 27 22 (by decide)
    rows27 rows3474 actual27 actual3474 refl27 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check27))

private theorem pair28 : RangePair 28 29 :=
  onePair 28 (pair_covered ret_all_complete scope ranks28 linked (by decide +kernel) 28 22 (by decide)
    rows28 rows3473 actual28 actual3473 refl28 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check28))

private theorem pair29 : RangePair 29 30 :=
  onePair 29 (pair_covered ret_all_complete scope ranks29 linked (by decide +kernel) 29 22 (by decide)
    rows29 rows3472 actual29 actual3472 refl29 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check29))

private theorem pair30 : RangePair 30 31 :=
  onePair 30 (pair_covered ret_all_complete scope ranks30 linked (by decide +kernel) 30 22 (by decide)
    rows30 rows3471 actual30 actual3471 refl30 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check30))

private theorem pair31 : RangePair 31 32 :=
  onePair 31 (pair_covered ret_all_complete scope ranks31 linked (by decide +kernel) 31 22 (by decide)
    rows31 rows3470 actual31 actual3470 refl31 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check31))

private theorem pair32 : RangePair 32 33 :=
  onePair 32 (pair_covered ret_all_complete scope ranks32 linked (by decide +kernel) 32 22 (by decide)
    rows32 rows3469 actual32 actual3469 refl32 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check32))

private theorem pair33 : RangePair 33 34 :=
  onePair 33 (pair_covered ret_all_complete scope ranks33 linked (by decide +kernel) 33 22 (by decide)
    rows33 rows3468 actual33 actual3468 refl33 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check33))

private theorem pair34 : RangePair 34 35 :=
  onePair 34 (pair_covered ret_all_complete scope ranks34 linked (by decide +kernel) 34 22 (by decide)
    rows34 rows3467 actual34 actual3467 refl34 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check34))

private theorem pair35 : RangePair 35 36 :=
  onePair 35 (pair_covered ret_all_complete scope ranks35 linked (by decide +kernel) 35 22 (by decide)
    rows35 rows3466 actual35 actual3466 refl35 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check35))

private theorem pair36 : RangePair 36 37 :=
  onePair 36 (pair_covered ret_all_complete scope ranks36 linked (by decide +kernel) 36 22 (by decide)
    rows36 rows3465 actual36 actual3465 refl36 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check36))

private theorem pair37 : RangePair 37 38 :=
  onePair 37 (pair_covered ret_all_complete scope ranks37 linked (by decide +kernel) 37 22 (by decide)
    rows37 rows3464 actual37 actual3464 refl37 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check37))

theorem complete : RangePair 16 38 := 
  (joinPair (joinPair (joinPair (joinPair pair16 pair17) (joinPair pair18 (joinPair pair19 pair20))) (joinPair (joinPair pair21 (joinPair pair22 pair23)) (joinPair pair24 (joinPair pair25 pair26)))) (joinPair (joinPair (joinPair pair27 pair28) (joinPair pair29 (joinPair pair30 pair31))) (joinPair (joinPair pair32 (joinPair pair33 pair34)) (joinPair pair35 (joinPair pair36 pair37)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0016_0038
