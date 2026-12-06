import Zimin.F42.BlockCatalogue.UpperBlocks.B0098_0111.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0098_0111
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk1920 {r : LabelGraph.Row} (h : r ∈ r001920) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2048 {r : LabelGraph.Row} (h : r ∈ r002048) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2176 {r : LabelGraph.Row} (h : r ∈ r002176) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk2304 {r : LabelGraph.Row} (h : r ∈ r002304) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk53376 {r : LabelGraph.Row} (h : r ∈ r053376) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk53504 {r : LabelGraph.Row} (h : r ∈ r053504) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk53632 {r : LabelGraph.Row} (h : r ∈ r053632) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk53760 {r : LabelGraph.Row} (h : r ∈ r053760) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src98 : rows98 = (r001920.drop 114).take 14 ++ (r002048.drop 0).take 11 := by decide +kernel
theorem actual98 (r : LabelGraph.Row) (hr : r ∈ rows98) : r ∈ blockRows := by
  rw [src98] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk1920 (mem_slice rfl h)) (fun h => chunk2048 (mem_slice rfl h))

private theorem src99 : rows99 = (r002048.drop 11).take 17 := by decide +kernel
theorem actual99 (r : LabelGraph.Row) (hr : r ∈ rows99) : r ∈ blockRows := by
  rw [src99] at hr
  exact chunk2048 (mem_slice rfl hr)

private theorem src100 : rows100 = (r002048.drop 28).take 17 := by decide +kernel
theorem actual100 (r : LabelGraph.Row) (hr : r ∈ rows100) : r ∈ blockRows := by
  rw [src100] at hr
  exact chunk2048 (mem_slice rfl hr)

private theorem src101 : rows101 = (r002048.drop 45).take 25 := by decide +kernel
theorem actual101 (r : LabelGraph.Row) (hr : r ∈ rows101) : r ∈ blockRows := by
  rw [src101] at hr
  exact chunk2048 (mem_slice rfl hr)

private theorem src102 : rows102 = (r002048.drop 70).take 25 := by decide +kernel
theorem actual102 (r : LabelGraph.Row) (hr : r ∈ rows102) : r ∈ blockRows := by
  rw [src102] at hr
  exact chunk2048 (mem_slice rfl hr)

private theorem src103 : rows103 = (r002048.drop 95).take 25 := by decide +kernel
theorem actual103 (r : LabelGraph.Row) (hr : r ∈ rows103) : r ∈ blockRows := by
  rw [src103] at hr
  exact chunk2048 (mem_slice rfl hr)

private theorem src104 : rows104 = (r002048.drop 120).take 8 ++ (r002176.drop 0).take 17 := by decide +kernel
theorem actual104 (r : LabelGraph.Row) (hr : r ∈ rows104) : r ∈ blockRows := by
  rw [src104] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2048 (mem_slice rfl h)) (fun h => chunk2176 (mem_slice rfl h))

private theorem src105 : rows105 = (r002176.drop 17).take 25 := by decide +kernel
theorem actual105 (r : LabelGraph.Row) (hr : r ∈ rows105) : r ∈ blockRows := by
  rw [src105] at hr
  exact chunk2176 (mem_slice rfl hr)

private theorem src106 : rows106 = (r002176.drop 42).take 25 := by decide +kernel
theorem actual106 (r : LabelGraph.Row) (hr : r ∈ rows106) : r ∈ blockRows := by
  rw [src106] at hr
  exact chunk2176 (mem_slice rfl hr)

private theorem src107 : rows107 = (r002176.drop 67).take 25 := by decide +kernel
theorem actual107 (r : LabelGraph.Row) (hr : r ∈ rows107) : r ∈ blockRows := by
  rw [src107] at hr
  exact chunk2176 (mem_slice rfl hr)

private theorem src108 : rows108 = (r002176.drop 92).take 25 := by decide +kernel
theorem actual108 (r : LabelGraph.Row) (hr : r ∈ rows108) : r ∈ blockRows := by
  rw [src108] at hr
  exact chunk2176 (mem_slice rfl hr)

private theorem src109 : rows109 = (r002176.drop 117).take 11 ++ (r002304.drop 0).take 6 := by decide +kernel
theorem actual109 (r : LabelGraph.Row) (hr : r ∈ rows109) : r ∈ blockRows := by
  rw [src109] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk2176 (mem_slice rfl h)) (fun h => chunk2304 (mem_slice rfl h))

private theorem src110 : rows110 = (r002304.drop 6).take 25 := by decide +kernel
theorem actual110 (r : LabelGraph.Row) (hr : r ∈ rows110) : r ∈ blockRows := by
  rw [src110] at hr
  exact chunk2304 (mem_slice rfl hr)

private theorem src3391 : rows3391 = (r053376.drop 103).take 25 := by decide +kernel
theorem actual3391 (r : LabelGraph.Row) (hr : r ∈ rows3391) : r ∈ blockRows := by
  rw [src3391] at hr
  exact chunk53376 (mem_slice rfl hr)

private theorem src3392 : rows3392 = (r053504.drop 0).take 17 := by decide +kernel
theorem actual3392 (r : LabelGraph.Row) (hr : r ∈ rows3392) : r ∈ blockRows := by
  rw [src3392] at hr
  exact chunk53504 (mem_slice rfl hr)

private theorem src3393 : rows3393 = (r053504.drop 17).take 25 := by decide +kernel
theorem actual3393 (r : LabelGraph.Row) (hr : r ∈ rows3393) : r ∈ blockRows := by
  rw [src3393] at hr
  exact chunk53504 (mem_slice rfl hr)

private theorem src3394 : rows3394 = (r053504.drop 42).take 25 := by decide +kernel
theorem actual3394 (r : LabelGraph.Row) (hr : r ∈ rows3394) : r ∈ blockRows := by
  rw [src3394] at hr
  exact chunk53504 (mem_slice rfl hr)

private theorem src3395 : rows3395 = (r053504.drop 67).take 25 := by decide +kernel
theorem actual3395 (r : LabelGraph.Row) (hr : r ∈ rows3395) : r ∈ blockRows := by
  rw [src3395] at hr
  exact chunk53504 (mem_slice rfl hr)

private theorem src3396 : rows3396 = (r053504.drop 92).take 25 := by decide +kernel
theorem actual3396 (r : LabelGraph.Row) (hr : r ∈ rows3396) : r ∈ blockRows := by
  rw [src3396] at hr
  exact chunk53504 (mem_slice rfl hr)

private theorem src3397 : rows3397 = (r053504.drop 117).take 11 ++ (r053632.drop 0).take 14 := by decide +kernel
theorem actual3397 (r : LabelGraph.Row) (hr : r ∈ rows3397) : r ∈ blockRows := by
  rw [src3397] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk53504 (mem_slice rfl h)) (fun h => chunk53632 (mem_slice rfl h))

private theorem src3398 : rows3398 = (r053632.drop 14).take 25 := by decide +kernel
theorem actual3398 (r : LabelGraph.Row) (hr : r ∈ rows3398) : r ∈ blockRows := by
  rw [src3398] at hr
  exact chunk53632 (mem_slice rfl hr)

private theorem src3399 : rows3399 = (r053632.drop 39).take 25 := by decide +kernel
theorem actual3399 (r : LabelGraph.Row) (hr : r ∈ rows3399) : r ∈ blockRows := by
  rw [src3399] at hr
  exact chunk53632 (mem_slice rfl hr)

private theorem src3400 : rows3400 = (r053632.drop 64).take 25 := by decide +kernel
theorem actual3400 (r : LabelGraph.Row) (hr : r ∈ rows3400) : r ∈ blockRows := by
  rw [src3400] at hr
  exact chunk53632 (mem_slice rfl hr)

private theorem src3401 : rows3401 = (r053632.drop 89).take 17 := by decide +kernel
theorem actual3401 (r : LabelGraph.Row) (hr : r ∈ rows3401) : r ∈ blockRows := by
  rw [src3401] at hr
  exact chunk53632 (mem_slice rfl hr)

private theorem src3402 : rows3402 = (r053632.drop 106).take 17 := by decide +kernel
theorem actual3402 (r : LabelGraph.Row) (hr : r ∈ rows3402) : r ∈ blockRows := by
  rw [src3402] at hr
  exact chunk53632 (mem_slice rfl hr)

private theorem src3403 : rows3403 = (r053632.drop 123).take 5 ++ (r053760.drop 0).take 20 := by decide +kernel
theorem actual3403 (r : LabelGraph.Row) (hr : r ∈ rows3403) : r ∈ blockRows := by
  rw [src3403] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk53632 (mem_slice rfl h)) (fun h => chunk53760 (mem_slice rfl h))

theorem refl98 : ∀ r ∈ rows98, ∃ q ∈ rows3403, MirrorRow r q :=
  reflectRow_reached rows98 rows3403 (by decide +kernel)

theorem refl99 : ∀ r ∈ rows99, ∃ q ∈ rows3402, MirrorRow r q :=
  reflectRow_reached rows99 rows3402 (by decide +kernel)

theorem refl100 : ∀ r ∈ rows100, ∃ q ∈ rows3401, MirrorRow r q :=
  reflectRow_reached rows100 rows3401 (by decide +kernel)

theorem refl101 : ∀ r ∈ rows101, ∃ q ∈ rows3400, MirrorRow r q :=
  reflectRow_reached rows101 rows3400 (by decide +kernel)

theorem refl102 : ∀ r ∈ rows102, ∃ q ∈ rows3399, MirrorRow r q :=
  reflectRow_reached rows102 rows3399 (by decide +kernel)

theorem refl103 : ∀ r ∈ rows103, ∃ q ∈ rows3398, MirrorRow r q :=
  reflectRow_reached rows103 rows3398 (by decide +kernel)

theorem refl104 : ∀ r ∈ rows104, ∃ q ∈ rows3397, MirrorRow r q :=
  reflectRow_reached rows104 rows3397 (by decide +kernel)

theorem refl105 : ∀ r ∈ rows105, ∃ q ∈ rows3396, MirrorRow r q :=
  reflectRow_reached rows105 rows3396 (by decide +kernel)

theorem refl106 : ∀ r ∈ rows106, ∃ q ∈ rows3395, MirrorRow r q :=
  reflectRow_reached rows106 rows3395 (by decide +kernel)

theorem refl107 : ∀ r ∈ rows107, ∃ q ∈ rows3394, MirrorRow r q :=
  reflectRow_reached rows107 rows3394 (by decide +kernel)

theorem refl108 : ∀ r ∈ rows108, ∃ q ∈ rows3393, MirrorRow r q :=
  reflectRow_reached rows108 rows3393 (by decide +kernel)

theorem refl109 : ∀ r ∈ rows109, ∃ q ∈ rows3392, MirrorRow r q :=
  reflectRow_reached rows109 rows3392 (by decide +kernel)

theorem refl110 : ∀ r ∈ rows110, ∃ q ∈ rows3391, MirrorRow r q :=
  reflectRow_reached rows110 rows3391 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair98 : RangePair 98 99 :=
  onePair 98 (pair_covered ret_all_complete scope ranks98 linked (by decide +kernel) 98 22 (by decide)
    rows98 rows3403 actual98 actual3403 refl98 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check98))

private theorem pair99 : RangePair 99 100 :=
  onePair 99 (pair_covered ret_all_complete scope ranks99 linked (by decide +kernel) 99 22 (by decide)
    rows99 rows3402 actual99 actual3402 refl99 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check99))

private theorem pair100 : RangePair 100 101 :=
  onePair 100 (pair_covered ret_all_complete scope ranks100 linked (by decide +kernel) 100 22 (by decide)
    rows100 rows3401 actual100 actual3401 refl100 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check100))

private theorem pair101 : RangePair 101 102 :=
  onePair 101 (pair_covered ret_all_complete scope ranks101 linked (by decide +kernel) 101 22 (by decide)
    rows101 rows3400 actual101 actual3400 refl101 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check101))

private theorem pair102 : RangePair 102 103 :=
  onePair 102 (pair_covered ret_all_complete scope ranks102 linked (by decide +kernel) 102 22 (by decide)
    rows102 rows3399 actual102 actual3399 refl102 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check102))

private theorem pair103 : RangePair 103 104 :=
  onePair 103 (pair_covered ret_all_complete scope ranks103 linked (by decide +kernel) 103 22 (by decide)
    rows103 rows3398 actual103 actual3398 refl103 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check103))

private theorem pair104 : RangePair 104 105 :=
  onePair 104 (pair_covered ret_all_complete scope ranks104 linked (by decide +kernel) 104 22 (by decide)
    rows104 rows3397 actual104 actual3397 refl104 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check104))

private theorem pair105 : RangePair 105 106 :=
  onePair 105 (pair_covered ret_all_complete scope ranks105 linked (by decide +kernel) 105 22 (by decide)
    rows105 rows3396 actual105 actual3396 refl105 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check105))

private theorem pair106 : RangePair 106 107 :=
  onePair 106 (pair_covered ret_all_complete scope ranks106 linked (by decide +kernel) 106 22 (by decide)
    rows106 rows3395 actual106 actual3395 refl106 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check106))

private theorem pair107 : RangePair 107 108 :=
  onePair 107 (pair_covered ret_all_complete scope ranks107 linked (by decide +kernel) 107 22 (by decide)
    rows107 rows3394 actual107 actual3394 refl107 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check107))

private theorem pair108 : RangePair 108 109 :=
  onePair 108 (pair_covered ret_all_complete scope ranks108 linked (by decide +kernel) 108 22 (by decide)
    rows108 rows3393 actual108 actual3393 refl108 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check108))

private theorem pair109 : RangePair 109 110 :=
  onePair 109 (pair_covered ret_all_complete scope ranks109 linked (by decide +kernel) 109 22 (by decide)
    rows109 rows3392 actual109 actual3392 refl109 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check109))

private theorem pair110 : RangePair 110 111 :=
  onePair 110 (pair_covered ret_all_complete scope ranks110 linked (by decide +kernel) 110 22 (by decide)
    rows110 rows3391 actual110 actual3391 refl110 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check110))

theorem complete : RangePair 98 111 := 
  (joinPair (joinPair (joinPair pair98 (joinPair pair99 pair100)) (joinPair pair101 (joinPair pair102 pair103))) (joinPair (joinPair pair104 (joinPair pair105 pair106)) (joinPair (joinPair pair107 pair108) (joinPair pair109 pair110))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0098_0111
