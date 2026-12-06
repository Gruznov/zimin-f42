import Zimin.F42.BlockCatalogue.UpperBlocks.B0191_0204.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0191_0204
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk3968 {r : LabelGraph.Row} (h : r ∈ r003968) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk4096 {r : LabelGraph.Row} (h : r ∈ r004096) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk4224 {r : LabelGraph.Row} (h : r ∈ r004224) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk51456 {r : LabelGraph.Row} (h : r ∈ r051456) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51584 {r : LabelGraph.Row} (h : r ∈ r051584) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51712 {r : LabelGraph.Row} (h : r ∈ r051712) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src191 : rows191 = (r003968.drop 63).take 25 := by decide +kernel
theorem actual191 (r : LabelGraph.Row) (hr : r ∈ rows191) : r ∈ blockRows := by
  rw [src191] at hr
  exact chunk3968 (mem_slice rfl hr)

private theorem src192 : rows192 = (r003968.drop 88).take 17 := by decide +kernel
theorem actual192 (r : LabelGraph.Row) (hr : r ∈ rows192) : r ∈ blockRows := by
  rw [src192] at hr
  exact chunk3968 (mem_slice rfl hr)

private theorem src193 : rows193 = (r003968.drop 105).take 23 ++ (r004096.drop 0).take 2 := by decide +kernel
theorem actual193 (r : LabelGraph.Row) (hr : r ∈ rows193) : r ∈ blockRows := by
  rw [src193] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk3968 (mem_slice rfl h)) (fun h => chunk4096 (mem_slice rfl h))

private theorem src194 : rows194 = (r004096.drop 2).take 25 := by decide +kernel
theorem actual194 (r : LabelGraph.Row) (hr : r ∈ rows194) : r ∈ blockRows := by
  rw [src194] at hr
  exact chunk4096 (mem_slice rfl hr)

private theorem src195 : rows195 = (r004096.drop 27).take 17 := by decide +kernel
theorem actual195 (r : LabelGraph.Row) (hr : r ∈ rows195) : r ∈ blockRows := by
  rw [src195] at hr
  exact chunk4096 (mem_slice rfl hr)

private theorem src196 : rows196 = (r004096.drop 44).take 17 := by decide +kernel
theorem actual196 (r : LabelGraph.Row) (hr : r ∈ rows196) : r ∈ blockRows := by
  rw [src196] at hr
  exact chunk4096 (mem_slice rfl hr)

private theorem src197 : rows197 = (r004096.drop 61).take 25 := by decide +kernel
theorem actual197 (r : LabelGraph.Row) (hr : r ∈ rows197) : r ∈ blockRows := by
  rw [src197] at hr
  exact chunk4096 (mem_slice rfl hr)

private theorem src198 : rows198 = (r004096.drop 86).take 25 := by decide +kernel
theorem actual198 (r : LabelGraph.Row) (hr : r ∈ rows198) : r ∈ blockRows := by
  rw [src198] at hr
  exact chunk4096 (mem_slice rfl hr)

private theorem src199 : rows199 = (r004096.drop 111).take 17 ++ (r004224.drop 0).take 8 := by decide +kernel
theorem actual199 (r : LabelGraph.Row) (hr : r ∈ rows199) : r ∈ blockRows := by
  rw [src199] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk4096 (mem_slice rfl h)) (fun h => chunk4224 (mem_slice rfl h))

private theorem src200 : rows200 = (r004224.drop 8).take 25 := by decide +kernel
theorem actual200 (r : LabelGraph.Row) (hr : r ∈ rows200) : r ∈ blockRows := by
  rw [src200] at hr
  exact chunk4224 (mem_slice rfl hr)

private theorem src201 : rows201 = (r004224.drop 33).take 25 := by decide +kernel
theorem actual201 (r : LabelGraph.Row) (hr : r ∈ rows201) : r ∈ blockRows := by
  rw [src201] at hr
  exact chunk4224 (mem_slice rfl hr)

private theorem src202 : rows202 = (r004224.drop 58).take 25 := by decide +kernel
theorem actual202 (r : LabelGraph.Row) (hr : r ∈ rows202) : r ∈ blockRows := by
  rw [src202] at hr
  exact chunk4224 (mem_slice rfl hr)

private theorem src203 : rows203 = (r004224.drop 83).take 25 := by decide +kernel
theorem actual203 (r : LabelGraph.Row) (hr : r ∈ rows203) : r ∈ blockRows := by
  rw [src203] at hr
  exact chunk4224 (mem_slice rfl hr)

private theorem src3298 : rows3298 = (r051456.drop 26).take 25 := by decide +kernel
theorem actual3298 (r : LabelGraph.Row) (hr : r ∈ rows3298) : r ∈ blockRows := by
  rw [src3298] at hr
  exact chunk51456 (mem_slice rfl hr)

private theorem src3299 : rows3299 = (r051456.drop 51).take 25 := by decide +kernel
theorem actual3299 (r : LabelGraph.Row) (hr : r ∈ rows3299) : r ∈ blockRows := by
  rw [src3299] at hr
  exact chunk51456 (mem_slice rfl hr)

private theorem src3300 : rows3300 = (r051456.drop 76).take 25 := by decide +kernel
theorem actual3300 (r : LabelGraph.Row) (hr : r ∈ rows3300) : r ∈ blockRows := by
  rw [src3300] at hr
  exact chunk51456 (mem_slice rfl hr)

private theorem src3301 : rows3301 = (r051456.drop 101).take 25 := by decide +kernel
theorem actual3301 (r : LabelGraph.Row) (hr : r ∈ rows3301) : r ∈ blockRows := by
  rw [src3301] at hr
  exact chunk51456 (mem_slice rfl hr)

private theorem src3302 : rows3302 = (r051456.drop 126).take 2 ++ (r051584.drop 0).take 23 := by decide +kernel
theorem actual3302 (r : LabelGraph.Row) (hr : r ∈ rows3302) : r ∈ blockRows := by
  rw [src3302] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51456 (mem_slice rfl h)) (fun h => chunk51584 (mem_slice rfl h))

private theorem src3303 : rows3303 = (r051584.drop 23).take 25 := by decide +kernel
theorem actual3303 (r : LabelGraph.Row) (hr : r ∈ rows3303) : r ∈ blockRows := by
  rw [src3303] at hr
  exact chunk51584 (mem_slice rfl hr)

private theorem src3304 : rows3304 = (r051584.drop 48).take 25 := by decide +kernel
theorem actual3304 (r : LabelGraph.Row) (hr : r ∈ rows3304) : r ∈ blockRows := by
  rw [src3304] at hr
  exact chunk51584 (mem_slice rfl hr)

private theorem src3305 : rows3305 = (r051584.drop 73).take 17 := by decide +kernel
theorem actual3305 (r : LabelGraph.Row) (hr : r ∈ rows3305) : r ∈ blockRows := by
  rw [src3305] at hr
  exact chunk51584 (mem_slice rfl hr)

private theorem src3306 : rows3306 = (r051584.drop 90).take 17 := by decide +kernel
theorem actual3306 (r : LabelGraph.Row) (hr : r ∈ rows3306) : r ∈ blockRows := by
  rw [src3306] at hr
  exact chunk51584 (mem_slice rfl hr)

private theorem src3307 : rows3307 = (r051584.drop 107).take 21 ++ (r051712.drop 0).take 4 := by decide +kernel
theorem actual3307 (r : LabelGraph.Row) (hr : r ∈ rows3307) : r ∈ blockRows := by
  rw [src3307] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51584 (mem_slice rfl h)) (fun h => chunk51712 (mem_slice rfl h))

private theorem src3308 : rows3308 = (r051712.drop 4).take 25 := by decide +kernel
theorem actual3308 (r : LabelGraph.Row) (hr : r ∈ rows3308) : r ∈ blockRows := by
  rw [src3308] at hr
  exact chunk51712 (mem_slice rfl hr)

private theorem src3309 : rows3309 = (r051712.drop 29).take 17 := by decide +kernel
theorem actual3309 (r : LabelGraph.Row) (hr : r ∈ rows3309) : r ∈ blockRows := by
  rw [src3309] at hr
  exact chunk51712 (mem_slice rfl hr)

private theorem src3310 : rows3310 = (r051712.drop 46).take 25 := by decide +kernel
theorem actual3310 (r : LabelGraph.Row) (hr : r ∈ rows3310) : r ∈ blockRows := by
  rw [src3310] at hr
  exact chunk51712 (mem_slice rfl hr)

theorem refl191 : ∀ r ∈ rows191, ∃ q ∈ rows3310, MirrorRow r q :=
  reflectRow_reached rows191 rows3310 (by decide +kernel)

theorem refl192 : ∀ r ∈ rows192, ∃ q ∈ rows3309, MirrorRow r q :=
  reflectRow_reached rows192 rows3309 (by decide +kernel)

theorem refl193 : ∀ r ∈ rows193, ∃ q ∈ rows3308, MirrorRow r q :=
  reflectRow_reached rows193 rows3308 (by decide +kernel)

theorem refl194 : ∀ r ∈ rows194, ∃ q ∈ rows3307, MirrorRow r q :=
  reflectRow_reached rows194 rows3307 (by decide +kernel)

theorem refl195 : ∀ r ∈ rows195, ∃ q ∈ rows3306, MirrorRow r q :=
  reflectRow_reached rows195 rows3306 (by decide +kernel)

theorem refl196 : ∀ r ∈ rows196, ∃ q ∈ rows3305, MirrorRow r q :=
  reflectRow_reached rows196 rows3305 (by decide +kernel)

theorem refl197 : ∀ r ∈ rows197, ∃ q ∈ rows3304, MirrorRow r q :=
  reflectRow_reached rows197 rows3304 (by decide +kernel)

theorem refl198 : ∀ r ∈ rows198, ∃ q ∈ rows3303, MirrorRow r q :=
  reflectRow_reached rows198 rows3303 (by decide +kernel)

theorem refl199 : ∀ r ∈ rows199, ∃ q ∈ rows3302, MirrorRow r q :=
  reflectRow_reached rows199 rows3302 (by decide +kernel)

theorem refl200 : ∀ r ∈ rows200, ∃ q ∈ rows3301, MirrorRow r q :=
  reflectRow_reached rows200 rows3301 (by decide +kernel)

theorem refl201 : ∀ r ∈ rows201, ∃ q ∈ rows3300, MirrorRow r q :=
  reflectRow_reached rows201 rows3300 (by decide +kernel)

theorem refl202 : ∀ r ∈ rows202, ∃ q ∈ rows3299, MirrorRow r q :=
  reflectRow_reached rows202 rows3299 (by decide +kernel)

theorem refl203 : ∀ r ∈ rows203, ∃ q ∈ rows3298, MirrorRow r q :=
  reflectRow_reached rows203 rows3298 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair191 : RangePair 191 192 :=
  onePair 191 (pair_covered ret_all_complete scope ranks191 linked (by decide +kernel) 191 22 (by decide)
    rows191 rows3310 actual191 actual3310 refl191 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check191))

private theorem pair192 : RangePair 192 193 :=
  onePair 192 (pair_covered ret_all_complete scope ranks192 linked (by decide +kernel) 192 22 (by decide)
    rows192 rows3309 actual192 actual3309 refl192 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check192))

private theorem pair193 : RangePair 193 194 :=
  onePair 193 (pair_covered ret_all_complete scope ranks193 linked (by decide +kernel) 193 22 (by decide)
    rows193 rows3308 actual193 actual3308 refl193 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check193))

private theorem pair194 : RangePair 194 195 :=
  onePair 194 (pair_covered ret_all_complete scope ranks194 linked (by decide +kernel) 194 22 (by decide)
    rows194 rows3307 actual194 actual3307 refl194 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check194))

private theorem pair195 : RangePair 195 196 :=
  onePair 195 (pair_covered ret_all_complete scope ranks195 linked (by decide +kernel) 195 22 (by decide)
    rows195 rows3306 actual195 actual3306 refl195 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check195))

private theorem pair196 : RangePair 196 197 :=
  onePair 196 (pair_covered ret_all_complete scope ranks196 linked (by decide +kernel) 196 22 (by decide)
    rows196 rows3305 actual196 actual3305 refl196 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check196))

private theorem pair197 : RangePair 197 198 :=
  onePair 197 (pair_covered ret_all_complete scope ranks197 linked (by decide +kernel) 197 22 (by decide)
    rows197 rows3304 actual197 actual3304 refl197 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check197))

private theorem pair198 : RangePair 198 199 :=
  onePair 198 (pair_covered ret_all_complete scope ranks198 linked (by decide +kernel) 198 22 (by decide)
    rows198 rows3303 actual198 actual3303 refl198 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check198))

private theorem pair199 : RangePair 199 200 :=
  onePair 199 (pair_covered ret_all_complete scope ranks199 linked (by decide +kernel) 199 22 (by decide)
    rows199 rows3302 actual199 actual3302 refl199 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check199))

private theorem pair200 : RangePair 200 201 :=
  onePair 200 (pair_covered ret_all_complete scope ranks200 linked (by decide +kernel) 200 22 (by decide)
    rows200 rows3301 actual200 actual3301 refl200 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check200))

private theorem pair201 : RangePair 201 202 :=
  onePair 201 (pair_covered ret_all_complete scope ranks201 linked (by decide +kernel) 201 22 (by decide)
    rows201 rows3300 actual201 actual3300 refl201 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check201))

private theorem pair202 : RangePair 202 203 :=
  onePair 202 (pair_covered ret_all_complete scope ranks202 linked (by decide +kernel) 202 22 (by decide)
    rows202 rows3299 actual202 actual3299 refl202 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check202))

private theorem pair203 : RangePair 203 204 :=
  onePair 203 (pair_covered ret_all_complete scope ranks203 linked (by decide +kernel) 203 22 (by decide)
    rows203 rows3298 actual203 actual3298 refl203 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check203))

theorem complete : RangePair 191 204 := 
  (joinPair (joinPair (joinPair pair191 (joinPair pair192 pair193)) (joinPair pair194 (joinPair pair195 pair196))) (joinPair (joinPair pair197 (joinPair pair198 pair199)) (joinPair (joinPair pair200 pair201) (joinPair pair202 pair203))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0191_0204
