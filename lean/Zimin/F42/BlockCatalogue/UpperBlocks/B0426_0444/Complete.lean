import Zimin.F42.BlockCatalogue.UpperBlocks.B0426_0444.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0426_0444
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk8832 {r : LabelGraph.Row} (h : r ∈ r008832) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk8960 {r : LabelGraph.Row} (h : r ∈ r008960) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk9088 {r : LabelGraph.Row} (h : r ∈ r009088) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk46592 {r : LabelGraph.Row} (h : r ∈ r046592) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk46720 {r : LabelGraph.Row} (h : r ∈ r046720) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk46848 {r : LabelGraph.Row} (h : r ∈ r046848) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src426 : rows426 = (r008832.drop 91).take 15 := by decide +kernel
theorem actual426 (r : LabelGraph.Row) (hr : r ∈ rows426) : r ∈ blockRows := by
  rw [src426] at hr
  exact chunk8832 (mem_slice rfl hr)

private theorem src427 : rows427 = (r008832.drop 106).take 15 := by decide +kernel
theorem actual427 (r : LabelGraph.Row) (hr : r ∈ rows427) : r ∈ blockRows := by
  rw [src427] at hr
  exact chunk8832 (mem_slice rfl hr)

private theorem src428 : rows428 = (r008832.drop 121).take 7 ++ (r008960.drop 0).take 8 := by decide +kernel
theorem actual428 (r : LabelGraph.Row) (hr : r ∈ rows428) : r ∈ blockRows := by
  rw [src428] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk8832 (mem_slice rfl h)) (fun h => chunk8960 (mem_slice rfl h))

private theorem src429 : rows429 = (r008960.drop 8).take 15 := by decide +kernel
theorem actual429 (r : LabelGraph.Row) (hr : r ∈ rows429) : r ∈ blockRows := by
  rw [src429] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src430 : rows430 = (r008960.drop 23).take 11 := by decide +kernel
theorem actual430 (r : LabelGraph.Row) (hr : r ∈ rows430) : r ∈ blockRows := by
  rw [src430] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src431 : rows431 = (r008960.drop 34).take 15 := by decide +kernel
theorem actual431 (r : LabelGraph.Row) (hr : r ∈ rows431) : r ∈ blockRows := by
  rw [src431] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src432 : rows432 = (r008960.drop 49).take 15 := by decide +kernel
theorem actual432 (r : LabelGraph.Row) (hr : r ∈ rows432) : r ∈ blockRows := by
  rw [src432] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src433 : rows433 = (r008960.drop 64).take 15 := by decide +kernel
theorem actual433 (r : LabelGraph.Row) (hr : r ∈ rows433) : r ∈ blockRows := by
  rw [src433] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src434 : rows434 = (r008960.drop 79).take 15 := by decide +kernel
theorem actual434 (r : LabelGraph.Row) (hr : r ∈ rows434) : r ∈ blockRows := by
  rw [src434] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src435 : rows435 = (r008960.drop 94).take 17 := by decide +kernel
theorem actual435 (r : LabelGraph.Row) (hr : r ∈ rows435) : r ∈ blockRows := by
  rw [src435] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src436 : rows436 = (r008960.drop 111).take 11 := by decide +kernel
theorem actual436 (r : LabelGraph.Row) (hr : r ∈ rows436) : r ∈ blockRows := by
  rw [src436] at hr
  exact chunk8960 (mem_slice rfl hr)

private theorem src437 : rows437 = (r008960.drop 122).take 6 ++ (r009088.drop 0).take 6 := by decide +kernel
theorem actual437 (r : LabelGraph.Row) (hr : r ∈ rows437) : r ∈ blockRows := by
  rw [src437] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk8960 (mem_slice rfl h)) (fun h => chunk9088 (mem_slice rfl h))

private theorem src438 : rows438 = (r009088.drop 6).take 15 := by decide +kernel
theorem actual438 (r : LabelGraph.Row) (hr : r ∈ rows438) : r ∈ blockRows := by
  rw [src438] at hr
  exact chunk9088 (mem_slice rfl hr)

private theorem src439 : rows439 = (r009088.drop 21).take 15 := by decide +kernel
theorem actual439 (r : LabelGraph.Row) (hr : r ∈ rows439) : r ∈ blockRows := by
  rw [src439] at hr
  exact chunk9088 (mem_slice rfl hr)

private theorem src440 : rows440 = (r009088.drop 36).take 15 := by decide +kernel
theorem actual440 (r : LabelGraph.Row) (hr : r ∈ rows440) : r ∈ blockRows := by
  rw [src440] at hr
  exact chunk9088 (mem_slice rfl hr)

private theorem src441 : rows441 = (r009088.drop 51).take 15 := by decide +kernel
theorem actual441 (r : LabelGraph.Row) (hr : r ∈ rows441) : r ∈ blockRows := by
  rw [src441] at hr
  exact chunk9088 (mem_slice rfl hr)

private theorem src442 : rows442 = (r009088.drop 66).take 15 := by decide +kernel
theorem actual442 (r : LabelGraph.Row) (hr : r ∈ rows442) : r ∈ blockRows := by
  rw [src442] at hr
  exact chunk9088 (mem_slice rfl hr)

private theorem src443 : rows443 = (r009088.drop 81).take 15 := by decide +kernel
theorem actual443 (r : LabelGraph.Row) (hr : r ∈ rows443) : r ∈ blockRows := by
  rw [src443] at hr
  exact chunk9088 (mem_slice rfl hr)

private theorem src3058 : rows3058 = (r046592.drop 38).take 15 := by decide +kernel
theorem actual3058 (r : LabelGraph.Row) (hr : r ∈ rows3058) : r ∈ blockRows := by
  rw [src3058] at hr
  exact chunk46592 (mem_slice rfl hr)

private theorem src3059 : rows3059 = (r046592.drop 53).take 15 := by decide +kernel
theorem actual3059 (r : LabelGraph.Row) (hr : r ∈ rows3059) : r ∈ blockRows := by
  rw [src3059] at hr
  exact chunk46592 (mem_slice rfl hr)

private theorem src3060 : rows3060 = (r046592.drop 68).take 15 := by decide +kernel
theorem actual3060 (r : LabelGraph.Row) (hr : r ∈ rows3060) : r ∈ blockRows := by
  rw [src3060] at hr
  exact chunk46592 (mem_slice rfl hr)

private theorem src3061 : rows3061 = (r046592.drop 83).take 15 := by decide +kernel
theorem actual3061 (r : LabelGraph.Row) (hr : r ∈ rows3061) : r ∈ blockRows := by
  rw [src3061] at hr
  exact chunk46592 (mem_slice rfl hr)

private theorem src3062 : rows3062 = (r046592.drop 98).take 15 := by decide +kernel
theorem actual3062 (r : LabelGraph.Row) (hr : r ∈ rows3062) : r ∈ blockRows := by
  rw [src3062] at hr
  exact chunk46592 (mem_slice rfl hr)

private theorem src3063 : rows3063 = (r046592.drop 113).take 15 := by decide +kernel
theorem actual3063 (r : LabelGraph.Row) (hr : r ∈ rows3063) : r ∈ blockRows := by
  rw [src3063] at hr
  exact chunk46592 (mem_slice rfl hr)

private theorem src3064 : rows3064 = (r046720.drop 0).take 12 := by decide +kernel
theorem actual3064 (r : LabelGraph.Row) (hr : r ∈ rows3064) : r ∈ blockRows := by
  rw [src3064] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3065 : rows3065 = (r046720.drop 12).take 11 := by decide +kernel
theorem actual3065 (r : LabelGraph.Row) (hr : r ∈ rows3065) : r ∈ blockRows := by
  rw [src3065] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3066 : rows3066 = (r046720.drop 23).take 17 := by decide +kernel
theorem actual3066 (r : LabelGraph.Row) (hr : r ∈ rows3066) : r ∈ blockRows := by
  rw [src3066] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3067 : rows3067 = (r046720.drop 40).take 15 := by decide +kernel
theorem actual3067 (r : LabelGraph.Row) (hr : r ∈ rows3067) : r ∈ blockRows := by
  rw [src3067] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3068 : rows3068 = (r046720.drop 55).take 15 := by decide +kernel
theorem actual3068 (r : LabelGraph.Row) (hr : r ∈ rows3068) : r ∈ blockRows := by
  rw [src3068] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3069 : rows3069 = (r046720.drop 70).take 15 := by decide +kernel
theorem actual3069 (r : LabelGraph.Row) (hr : r ∈ rows3069) : r ∈ blockRows := by
  rw [src3069] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3070 : rows3070 = (r046720.drop 85).take 15 := by decide +kernel
theorem actual3070 (r : LabelGraph.Row) (hr : r ∈ rows3070) : r ∈ blockRows := by
  rw [src3070] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3071 : rows3071 = (r046720.drop 100).take 11 := by decide +kernel
theorem actual3071 (r : LabelGraph.Row) (hr : r ∈ rows3071) : r ∈ blockRows := by
  rw [src3071] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3072 : rows3072 = (r046720.drop 111).take 15 := by decide +kernel
theorem actual3072 (r : LabelGraph.Row) (hr : r ∈ rows3072) : r ∈ blockRows := by
  rw [src3072] at hr
  exact chunk46720 (mem_slice rfl hr)

private theorem src3073 : rows3073 = (r046720.drop 126).take 2 ++ (r046848.drop 0).take 13 := by decide +kernel
theorem actual3073 (r : LabelGraph.Row) (hr : r ∈ rows3073) : r ∈ blockRows := by
  rw [src3073] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk46720 (mem_slice rfl h)) (fun h => chunk46848 (mem_slice rfl h))

private theorem src3074 : rows3074 = (r046848.drop 13).take 15 := by decide +kernel
theorem actual3074 (r : LabelGraph.Row) (hr : r ∈ rows3074) : r ∈ blockRows := by
  rw [src3074] at hr
  exact chunk46848 (mem_slice rfl hr)

private theorem src3075 : rows3075 = (r046848.drop 28).take 15 := by decide +kernel
theorem actual3075 (r : LabelGraph.Row) (hr : r ∈ rows3075) : r ∈ blockRows := by
  rw [src3075] at hr
  exact chunk46848 (mem_slice rfl hr)

theorem refl426 : ∀ r ∈ rows426, ∃ q ∈ rows3075, MirrorRow r q :=
  reflectRow_reached rows426 rows3075 (by decide +kernel)

theorem refl427 : ∀ r ∈ rows427, ∃ q ∈ rows3074, MirrorRow r q :=
  reflectRow_reached rows427 rows3074 (by decide +kernel)

theorem refl428 : ∀ r ∈ rows428, ∃ q ∈ rows3073, MirrorRow r q :=
  reflectRow_reached rows428 rows3073 (by decide +kernel)

theorem refl429 : ∀ r ∈ rows429, ∃ q ∈ rows3072, MirrorRow r q :=
  reflectRow_reached rows429 rows3072 (by decide +kernel)

theorem refl430 : ∀ r ∈ rows430, ∃ q ∈ rows3071, MirrorRow r q :=
  reflectRow_reached rows430 rows3071 (by decide +kernel)

theorem refl431 : ∀ r ∈ rows431, ∃ q ∈ rows3070, MirrorRow r q :=
  reflectRow_reached rows431 rows3070 (by decide +kernel)

theorem refl432 : ∀ r ∈ rows432, ∃ q ∈ rows3069, MirrorRow r q :=
  reflectRow_reached rows432 rows3069 (by decide +kernel)

theorem refl433 : ∀ r ∈ rows433, ∃ q ∈ rows3068, MirrorRow r q :=
  reflectRow_reached rows433 rows3068 (by decide +kernel)

theorem refl434 : ∀ r ∈ rows434, ∃ q ∈ rows3067, MirrorRow r q :=
  reflectRow_reached rows434 rows3067 (by decide +kernel)

theorem refl435 : ∀ r ∈ rows435, ∃ q ∈ rows3066, MirrorRow r q :=
  reflectRow_reached rows435 rows3066 (by decide +kernel)

theorem refl436 : ∀ r ∈ rows436, ∃ q ∈ rows3065, MirrorRow r q :=
  reflectRow_reached rows436 rows3065 (by decide +kernel)

theorem refl437 : ∀ r ∈ rows437, ∃ q ∈ rows3064, MirrorRow r q :=
  reflectRow_reached rows437 rows3064 (by decide +kernel)

theorem refl438 : ∀ r ∈ rows438, ∃ q ∈ rows3063, MirrorRow r q :=
  reflectRow_reached rows438 rows3063 (by decide +kernel)

theorem refl439 : ∀ r ∈ rows439, ∃ q ∈ rows3062, MirrorRow r q :=
  reflectRow_reached rows439 rows3062 (by decide +kernel)

theorem refl440 : ∀ r ∈ rows440, ∃ q ∈ rows3061, MirrorRow r q :=
  reflectRow_reached rows440 rows3061 (by decide +kernel)

theorem refl441 : ∀ r ∈ rows441, ∃ q ∈ rows3060, MirrorRow r q :=
  reflectRow_reached rows441 rows3060 (by decide +kernel)

theorem refl442 : ∀ r ∈ rows442, ∃ q ∈ rows3059, MirrorRow r q :=
  reflectRow_reached rows442 rows3059 (by decide +kernel)

theorem refl443 : ∀ r ∈ rows443, ∃ q ∈ rows3058, MirrorRow r q :=
  reflectRow_reached rows443 rows3058 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair426 : RangePair 426 427 :=
  onePair 426 (pair_covered ret_all_complete scope ranks426 linked (by decide +kernel) 426 22 (by decide)
    rows426 rows3075 actual426 actual3075 refl426 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check426))

private theorem pair427 : RangePair 427 428 :=
  onePair 427 (pair_covered ret_all_complete scope ranks427 linked (by decide +kernel) 427 22 (by decide)
    rows427 rows3074 actual427 actual3074 refl427 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check427))

private theorem pair428 : RangePair 428 429 :=
  onePair 428 (pair_covered ret_all_complete scope ranks428 linked (by decide +kernel) 428 22 (by decide)
    rows428 rows3073 actual428 actual3073 refl428 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check428))

private theorem pair429 : RangePair 429 430 :=
  onePair 429 (pair_covered ret_all_complete scope ranks429 linked (by decide +kernel) 429 22 (by decide)
    rows429 rows3072 actual429 actual3072 refl429 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check429))

private theorem pair430 : RangePair 430 431 :=
  onePair 430 (pair_covered ret_all_complete scope ranks430 linked (by decide +kernel) 430 22 (by decide)
    rows430 rows3071 actual430 actual3071 refl430 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check430))

private theorem pair431 : RangePair 431 432 :=
  onePair 431 (pair_covered ret_all_complete scope ranks431 linked (by decide +kernel) 431 22 (by decide)
    rows431 rows3070 actual431 actual3070 refl431 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check431))

private theorem pair432 : RangePair 432 433 :=
  onePair 432 (pair_covered ret_all_complete scope ranks432 linked (by decide +kernel) 432 22 (by decide)
    rows432 rows3069 actual432 actual3069 refl432 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check432))

private theorem pair433 : RangePair 433 434 :=
  onePair 433 (pair_covered ret_all_complete scope ranks433 linked (by decide +kernel) 433 22 (by decide)
    rows433 rows3068 actual433 actual3068 refl433 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check433))

private theorem pair434 : RangePair 434 435 :=
  onePair 434 (pair_covered ret_all_complete scope ranks434 linked (by decide +kernel) 434 22 (by decide)
    rows434 rows3067 actual434 actual3067 refl434 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check434))

private theorem pair435 : RangePair 435 436 :=
  onePair 435 (pair_covered ret_all_complete scope ranks435 linked (by decide +kernel) 435 22 (by decide)
    rows435 rows3066 actual435 actual3066 refl435 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check435))

private theorem pair436 : RangePair 436 437 :=
  onePair 436 (pair_covered ret_all_complete scope ranks436 linked (by decide +kernel) 436 22 (by decide)
    rows436 rows3065 actual436 actual3065 refl436 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check436))

private theorem pair437 : RangePair 437 438 :=
  onePair 437 (pair_covered ret_all_complete scope ranks437 linked (by decide +kernel) 437 22 (by decide)
    rows437 rows3064 actual437 actual3064 refl437 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check437))

private theorem pair438 : RangePair 438 439 :=
  onePair 438 (pair_covered ret_all_complete scope ranks438 linked (by decide +kernel) 438 22 (by decide)
    rows438 rows3063 actual438 actual3063 refl438 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check438))

private theorem pair439 : RangePair 439 440 :=
  onePair 439 (pair_covered ret_all_complete scope ranks439 linked (by decide +kernel) 439 22 (by decide)
    rows439 rows3062 actual439 actual3062 refl439 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check439))

private theorem pair440 : RangePair 440 441 :=
  onePair 440 (pair_covered ret_all_complete scope ranks440 linked (by decide +kernel) 440 22 (by decide)
    rows440 rows3061 actual440 actual3061 refl440 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check440))

private theorem pair441 : RangePair 441 442 :=
  onePair 441 (pair_covered ret_all_complete scope ranks441 linked (by decide +kernel) 441 22 (by decide)
    rows441 rows3060 actual441 actual3060 refl441 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check441))

private theorem pair442 : RangePair 442 443 :=
  onePair 442 (pair_covered ret_all_complete scope ranks442 linked (by decide +kernel) 442 22 (by decide)
    rows442 rows3059 actual442 actual3059 refl442 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check442))

private theorem pair443 : RangePair 443 444 :=
  onePair 443 (pair_covered ret_all_complete scope ranks443 linked (by decide +kernel) 443 22 (by decide)
    rows443 rows3058 actual443 actual3058 refl443 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check443))

theorem complete : RangePair 426 444 := 
  (joinPair (joinPair (joinPair (joinPair pair426 pair427) (joinPair pair428 pair429)) (joinPair (joinPair pair430 pair431) (joinPair pair432 (joinPair pair433 pair434)))) (joinPair (joinPair (joinPair pair435 pair436) (joinPair pair437 pair438)) (joinPair (joinPair pair439 pair440) (joinPair pair441 (joinPair pair442 pair443)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0426_0444
