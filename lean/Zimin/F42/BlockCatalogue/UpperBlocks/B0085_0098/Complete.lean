import Zimin.F42.BlockCatalogue.UpperBlocks.B0085_0098.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0085_0098
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk1664 {r : LabelGraph.Row} (h : r ∈ r001664) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1792 {r : LabelGraph.Row} (h : r ∈ r001792) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1920 {r : LabelGraph.Row} (h : r ∈ r001920) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk53760 {r : LabelGraph.Row} (h : r ∈ r053760) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk53888 {r : LabelGraph.Row} (h : r ∈ r053888) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54016 {r : LabelGraph.Row} (h : r ∈ r054016) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src85 : rows85 = (r001664.drop 77).take 25 := by decide +kernel
theorem actual85 (r : LabelGraph.Row) (hr : r ∈ rows85) : r ∈ blockRows := by
  rw [src85] at hr
  exact chunk1664 (mem_slice rfl hr)

private theorem src86 : rows86 = (r001664.drop 102).take 25 := by decide +kernel
theorem actual86 (r : LabelGraph.Row) (hr : r ∈ rows86) : r ∈ blockRows := by
  rw [src86] at hr
  exact chunk1664 (mem_slice rfl hr)

private theorem src87 : rows87 = (r001664.drop 127).take 1 ++ (r001792.drop 0).take 16 := by decide +kernel
theorem actual87 (r : LabelGraph.Row) (hr : r ∈ rows87) : r ∈ blockRows := by
  rw [src87] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk1664 (mem_slice rfl h)) (fun h => chunk1792 (mem_slice rfl h))

private theorem src88 : rows88 = (r001792.drop 16).take 25 := by decide +kernel
theorem actual88 (r : LabelGraph.Row) (hr : r ∈ rows88) : r ∈ blockRows := by
  rw [src88] at hr
  exact chunk1792 (mem_slice rfl hr)

private theorem src89 : rows89 = (r001792.drop 41).take 25 := by decide +kernel
theorem actual89 (r : LabelGraph.Row) (hr : r ∈ rows89) : r ∈ blockRows := by
  rw [src89] at hr
  exact chunk1792 (mem_slice rfl hr)

private theorem src90 : rows90 = (r001792.drop 66).take 17 := by decide +kernel
theorem actual90 (r : LabelGraph.Row) (hr : r ∈ rows90) : r ∈ blockRows := by
  rw [src90] at hr
  exact chunk1792 (mem_slice rfl hr)

private theorem src91 : rows91 = (r001792.drop 83).take 25 := by decide +kernel
theorem actual91 (r : LabelGraph.Row) (hr : r ∈ rows91) : r ∈ blockRows := by
  rw [src91] at hr
  exact chunk1792 (mem_slice rfl hr)

private theorem src92 : rows92 = (r001792.drop 108).take 20 ++ (r001920.drop 0).take 5 := by decide +kernel
theorem actual92 (r : LabelGraph.Row) (hr : r ∈ rows92) : r ∈ blockRows := by
  rw [src92] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk1792 (mem_slice rfl h)) (fun h => chunk1920 (mem_slice rfl h))

private theorem src93 : rows93 = (r001920.drop 5).take 17 := by decide +kernel
theorem actual93 (r : LabelGraph.Row) (hr : r ∈ rows93) : r ∈ blockRows := by
  rw [src93] at hr
  exact chunk1920 (mem_slice rfl hr)

private theorem src94 : rows94 = (r001920.drop 22).take 25 := by decide +kernel
theorem actual94 (r : LabelGraph.Row) (hr : r ∈ rows94) : r ∈ blockRows := by
  rw [src94] at hr
  exact chunk1920 (mem_slice rfl hr)

private theorem src95 : rows95 = (r001920.drop 47).take 25 := by decide +kernel
theorem actual95 (r : LabelGraph.Row) (hr : r ∈ rows95) : r ∈ blockRows := by
  rw [src95] at hr
  exact chunk1920 (mem_slice rfl hr)

private theorem src96 : rows96 = (r001920.drop 72).take 17 := by decide +kernel
theorem actual96 (r : LabelGraph.Row) (hr : r ∈ rows96) : r ∈ blockRows := by
  rw [src96] at hr
  exact chunk1920 (mem_slice rfl hr)

private theorem src97 : rows97 = (r001920.drop 89).take 25 := by decide +kernel
theorem actual97 (r : LabelGraph.Row) (hr : r ∈ rows97) : r ∈ blockRows := by
  rw [src97] at hr
  exact chunk1920 (mem_slice rfl hr)

private theorem src3404 : rows3404 = (r053760.drop 20).take 25 := by decide +kernel
theorem actual3404 (r : LabelGraph.Row) (hr : r ∈ rows3404) : r ∈ blockRows := by
  rw [src3404] at hr
  exact chunk53760 (mem_slice rfl hr)

private theorem src3405 : rows3405 = (r053760.drop 45).take 17 := by decide +kernel
theorem actual3405 (r : LabelGraph.Row) (hr : r ∈ rows3405) : r ∈ blockRows := by
  rw [src3405] at hr
  exact chunk53760 (mem_slice rfl hr)

private theorem src3406 : rows3406 = (r053760.drop 62).take 25 := by decide +kernel
theorem actual3406 (r : LabelGraph.Row) (hr : r ∈ rows3406) : r ∈ blockRows := by
  rw [src3406] at hr
  exact chunk53760 (mem_slice rfl hr)

private theorem src3407 : rows3407 = (r053760.drop 87).take 25 := by decide +kernel
theorem actual3407 (r : LabelGraph.Row) (hr : r ∈ rows3407) : r ∈ blockRows := by
  rw [src3407] at hr
  exact chunk53760 (mem_slice rfl hr)

private theorem src3408 : rows3408 = (r053760.drop 112).take 16 ++ (r053888.drop 0).take 1 := by decide +kernel
theorem actual3408 (r : LabelGraph.Row) (hr : r ∈ rows3408) : r ∈ blockRows := by
  rw [src3408] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk53760 (mem_slice rfl h)) (fun h => chunk53888 (mem_slice rfl h))

private theorem src3409 : rows3409 = (r053888.drop 1).take 25 := by decide +kernel
theorem actual3409 (r : LabelGraph.Row) (hr : r ∈ rows3409) : r ∈ blockRows := by
  rw [src3409] at hr
  exact chunk53888 (mem_slice rfl hr)

private theorem src3410 : rows3410 = (r053888.drop 26).take 25 := by decide +kernel
theorem actual3410 (r : LabelGraph.Row) (hr : r ∈ rows3410) : r ∈ blockRows := by
  rw [src3410] at hr
  exact chunk53888 (mem_slice rfl hr)

private theorem src3411 : rows3411 = (r053888.drop 51).take 17 := by decide +kernel
theorem actual3411 (r : LabelGraph.Row) (hr : r ∈ rows3411) : r ∈ blockRows := by
  rw [src3411] at hr
  exact chunk53888 (mem_slice rfl hr)

private theorem src3412 : rows3412 = (r053888.drop 68).take 25 := by decide +kernel
theorem actual3412 (r : LabelGraph.Row) (hr : r ∈ rows3412) : r ∈ blockRows := by
  rw [src3412] at hr
  exact chunk53888 (mem_slice rfl hr)

private theorem src3413 : rows3413 = (r053888.drop 93).take 25 := by decide +kernel
theorem actual3413 (r : LabelGraph.Row) (hr : r ∈ rows3413) : r ∈ blockRows := by
  rw [src3413] at hr
  exact chunk53888 (mem_slice rfl hr)

private theorem src3414 : rows3414 = (r053888.drop 118).take 10 ++ (r054016.drop 0).take 7 := by decide +kernel
theorem actual3414 (r : LabelGraph.Row) (hr : r ∈ rows3414) : r ∈ blockRows := by
  rw [src3414] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk53888 (mem_slice rfl h)) (fun h => chunk54016 (mem_slice rfl h))

private theorem src3415 : rows3415 = (r054016.drop 7).take 25 := by decide +kernel
theorem actual3415 (r : LabelGraph.Row) (hr : r ∈ rows3415) : r ∈ blockRows := by
  rw [src3415] at hr
  exact chunk54016 (mem_slice rfl hr)

private theorem src3416 : rows3416 = (r054016.drop 32).take 25 := by decide +kernel
theorem actual3416 (r : LabelGraph.Row) (hr : r ∈ rows3416) : r ∈ blockRows := by
  rw [src3416] at hr
  exact chunk54016 (mem_slice rfl hr)

theorem refl85 : ∀ r ∈ rows85, ∃ q ∈ rows3416, MirrorRow r q :=
  reflectRow_reached rows85 rows3416 (by decide +kernel)

theorem refl86 : ∀ r ∈ rows86, ∃ q ∈ rows3415, MirrorRow r q :=
  reflectRow_reached rows86 rows3415 (by decide +kernel)

theorem refl87 : ∀ r ∈ rows87, ∃ q ∈ rows3414, MirrorRow r q :=
  reflectRow_reached rows87 rows3414 (by decide +kernel)

theorem refl88 : ∀ r ∈ rows88, ∃ q ∈ rows3413, MirrorRow r q :=
  reflectRow_reached rows88 rows3413 (by decide +kernel)

theorem refl89 : ∀ r ∈ rows89, ∃ q ∈ rows3412, MirrorRow r q :=
  reflectRow_reached rows89 rows3412 (by decide +kernel)

theorem refl90 : ∀ r ∈ rows90, ∃ q ∈ rows3411, MirrorRow r q :=
  reflectRow_reached rows90 rows3411 (by decide +kernel)

theorem refl91 : ∀ r ∈ rows91, ∃ q ∈ rows3410, MirrorRow r q :=
  reflectRow_reached rows91 rows3410 (by decide +kernel)

theorem refl92 : ∀ r ∈ rows92, ∃ q ∈ rows3409, MirrorRow r q :=
  reflectRow_reached rows92 rows3409 (by decide +kernel)

theorem refl93 : ∀ r ∈ rows93, ∃ q ∈ rows3408, MirrorRow r q :=
  reflectRow_reached rows93 rows3408 (by decide +kernel)

theorem refl94 : ∀ r ∈ rows94, ∃ q ∈ rows3407, MirrorRow r q :=
  reflectRow_reached rows94 rows3407 (by decide +kernel)

theorem refl95 : ∀ r ∈ rows95, ∃ q ∈ rows3406, MirrorRow r q :=
  reflectRow_reached rows95 rows3406 (by decide +kernel)

theorem refl96 : ∀ r ∈ rows96, ∃ q ∈ rows3405, MirrorRow r q :=
  reflectRow_reached rows96 rows3405 (by decide +kernel)

theorem refl97 : ∀ r ∈ rows97, ∃ q ∈ rows3404, MirrorRow r q :=
  reflectRow_reached rows97 rows3404 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair85 : RangePair 85 86 :=
  onePair 85 (pair_covered ret_all_complete scope ranks85 linked (by decide +kernel) 85 22 (by decide)
    rows85 rows3416 actual85 actual3416 refl85 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check85))

private theorem pair86 : RangePair 86 87 :=
  onePair 86 (pair_covered ret_all_complete scope ranks86 linked (by decide +kernel) 86 22 (by decide)
    rows86 rows3415 actual86 actual3415 refl86 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check86))

private theorem pair87 : RangePair 87 88 :=
  onePair 87 (pair_covered ret_all_complete scope ranks87 linked (by decide +kernel) 87 22 (by decide)
    rows87 rows3414 actual87 actual3414 refl87 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check87))

private theorem pair88 : RangePair 88 89 :=
  onePair 88 (pair_covered ret_all_complete scope ranks88 linked (by decide +kernel) 88 22 (by decide)
    rows88 rows3413 actual88 actual3413 refl88 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check88))

private theorem pair89 : RangePair 89 90 :=
  onePair 89 (pair_covered ret_all_complete scope ranks89 linked (by decide +kernel) 89 22 (by decide)
    rows89 rows3412 actual89 actual3412 refl89 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check89))

private theorem pair90 : RangePair 90 91 :=
  onePair 90 (pair_covered ret_all_complete scope ranks90 linked (by decide +kernel) 90 22 (by decide)
    rows90 rows3411 actual90 actual3411 refl90 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check90))

private theorem pair91 : RangePair 91 92 :=
  onePair 91 (pair_covered ret_all_complete scope ranks91 linked (by decide +kernel) 91 22 (by decide)
    rows91 rows3410 actual91 actual3410 refl91 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check91))

private theorem pair92 : RangePair 92 93 :=
  onePair 92 (pair_covered ret_all_complete scope ranks92 linked (by decide +kernel) 92 22 (by decide)
    rows92 rows3409 actual92 actual3409 refl92 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check92))

private theorem pair93 : RangePair 93 94 :=
  onePair 93 (pair_covered ret_all_complete scope ranks93 linked (by decide +kernel) 93 22 (by decide)
    rows93 rows3408 actual93 actual3408 refl93 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check93))

private theorem pair94 : RangePair 94 95 :=
  onePair 94 (pair_covered ret_all_complete scope ranks94 linked (by decide +kernel) 94 22 (by decide)
    rows94 rows3407 actual94 actual3407 refl94 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check94))

private theorem pair95 : RangePair 95 96 :=
  onePair 95 (pair_covered ret_all_complete scope ranks95 linked (by decide +kernel) 95 22 (by decide)
    rows95 rows3406 actual95 actual3406 refl95 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check95))

private theorem pair96 : RangePair 96 97 :=
  onePair 96 (pair_covered ret_all_complete scope ranks96 linked (by decide +kernel) 96 22 (by decide)
    rows96 rows3405 actual96 actual3405 refl96 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check96))

private theorem pair97 : RangePair 97 98 :=
  onePair 97 (pair_covered ret_all_complete scope ranks97 linked (by decide +kernel) 97 22 (by decide)
    rows97 rows3404 actual97 actual3404 refl97 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check97))

theorem complete : RangePair 85 98 := 
  (joinPair (joinPair (joinPair pair85 (joinPair pair86 pair87)) (joinPair pair88 (joinPair pair89 pair90))) (joinPair (joinPair pair91 (joinPair pair92 pair93)) (joinPair (joinPair pair94 pair95) (joinPair pair96 pair97))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0085_0098
