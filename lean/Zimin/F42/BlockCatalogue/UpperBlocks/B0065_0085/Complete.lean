import Zimin.F42.BlockCatalogue.UpperBlocks.B0065_0085.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0065_0085
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk1280 {r : LabelGraph.Row} (h : r ∈ r001280) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1408 {r : LabelGraph.Row} (h : r ∈ r001408) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1536 {r : LabelGraph.Row} (h : r ∈ r001536) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1664 {r : LabelGraph.Row} (h : r ∈ r001664) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk54016 {r : LabelGraph.Row} (h : r ∈ r054016) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54144 {r : LabelGraph.Row} (h : r ∈ r054144) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54272 {r : LabelGraph.Row} (h : r ∈ r054272) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54400 {r : LabelGraph.Row} (h : r ∈ r054400) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src65 : rows65 = (r001280.drop 73).take 25 := by decide +kernel
theorem actual65 (r : LabelGraph.Row) (hr : r ∈ rows65) : r ∈ blockRows := by
  rw [src65] at hr
  exact chunk1280 (mem_slice rfl hr)

private theorem src66 : rows66 = (r001280.drop 98).take 9 := by decide +kernel
theorem actual66 (r : LabelGraph.Row) (hr : r ∈ rows66) : r ∈ blockRows := by
  rw [src66] at hr
  exact chunk1280 (mem_slice rfl hr)

private theorem src67 : rows67 = (r001280.drop 107).take 17 := by decide +kernel
theorem actual67 (r : LabelGraph.Row) (hr : r ∈ rows67) : r ∈ blockRows := by
  rw [src67] at hr
  exact chunk1280 (mem_slice rfl hr)

private theorem src68 : rows68 = (r001280.drop 124).take 4 ++ (r001408.drop 0).take 13 := by decide +kernel
theorem actual68 (r : LabelGraph.Row) (hr : r ∈ rows68) : r ∈ blockRows := by
  rw [src68] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk1280 (mem_slice rfl h)) (fun h => chunk1408 (mem_slice rfl h))

private theorem src69 : rows69 = (r001408.drop 13).take 17 := by decide +kernel
theorem actual69 (r : LabelGraph.Row) (hr : r ∈ rows69) : r ∈ blockRows := by
  rw [src69] at hr
  exact chunk1408 (mem_slice rfl hr)

private theorem src70 : rows70 = (r001408.drop 30).take 17 := by decide +kernel
theorem actual70 (r : LabelGraph.Row) (hr : r ∈ rows70) : r ∈ blockRows := by
  rw [src70] at hr
  exact chunk1408 (mem_slice rfl hr)

private theorem src71 : rows71 = (r001408.drop 47).take 17 := by decide +kernel
theorem actual71 (r : LabelGraph.Row) (hr : r ∈ rows71) : r ∈ blockRows := by
  rw [src71] at hr
  exact chunk1408 (mem_slice rfl hr)

private theorem src72 : rows72 = (r001408.drop 64).take 17 := by decide +kernel
theorem actual72 (r : LabelGraph.Row) (hr : r ∈ rows72) : r ∈ blockRows := by
  rw [src72] at hr
  exact chunk1408 (mem_slice rfl hr)

private theorem src73 : rows73 = (r001408.drop 81).take 17 := by decide +kernel
theorem actual73 (r : LabelGraph.Row) (hr : r ∈ rows73) : r ∈ blockRows := by
  rw [src73] at hr
  exact chunk1408 (mem_slice rfl hr)

private theorem src74 : rows74 = (r001408.drop 98).take 17 := by decide +kernel
theorem actual74 (r : LabelGraph.Row) (hr : r ∈ rows74) : r ∈ blockRows := by
  rw [src74] at hr
  exact chunk1408 (mem_slice rfl hr)

private theorem src75 : rows75 = (r001408.drop 115).take 13 ++ (r001536.drop 0).take 4 := by decide +kernel
theorem actual75 (r : LabelGraph.Row) (hr : r ∈ rows75) : r ∈ blockRows := by
  rw [src75] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk1408 (mem_slice rfl h)) (fun h => chunk1536 (mem_slice rfl h))

private theorem src76 : rows76 = (r001536.drop 4).take 17 := by decide +kernel
theorem actual76 (r : LabelGraph.Row) (hr : r ∈ rows76) : r ∈ blockRows := by
  rw [src76] at hr
  exact chunk1536 (mem_slice rfl hr)

private theorem src77 : rows77 = (r001536.drop 21).take 17 := by decide +kernel
theorem actual77 (r : LabelGraph.Row) (hr : r ∈ rows77) : r ∈ blockRows := by
  rw [src77] at hr
  exact chunk1536 (mem_slice rfl hr)

private theorem src78 : rows78 = (r001536.drop 38).take 17 := by decide +kernel
theorem actual78 (r : LabelGraph.Row) (hr : r ∈ rows78) : r ∈ blockRows := by
  rw [src78] at hr
  exact chunk1536 (mem_slice rfl hr)

private theorem src79 : rows79 = (r001536.drop 55).take 25 := by decide +kernel
theorem actual79 (r : LabelGraph.Row) (hr : r ∈ rows79) : r ∈ blockRows := by
  rw [src79] at hr
  exact chunk1536 (mem_slice rfl hr)

private theorem src80 : rows80 = (r001536.drop 80).take 25 := by decide +kernel
theorem actual80 (r : LabelGraph.Row) (hr : r ∈ rows80) : r ∈ blockRows := by
  rw [src80] at hr
  exact chunk1536 (mem_slice rfl hr)

private theorem src81 : rows81 = (r001536.drop 105).take 23 ++ (r001664.drop 0).take 2 := by decide +kernel
theorem actual81 (r : LabelGraph.Row) (hr : r ∈ rows81) : r ∈ blockRows := by
  rw [src81] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk1536 (mem_slice rfl h)) (fun h => chunk1664 (mem_slice rfl h))

private theorem src82 : rows82 = (r001664.drop 2).take 25 := by decide +kernel
theorem actual82 (r : LabelGraph.Row) (hr : r ∈ rows82) : r ∈ blockRows := by
  rw [src82] at hr
  exact chunk1664 (mem_slice rfl hr)

private theorem src83 : rows83 = (r001664.drop 27).take 25 := by decide +kernel
theorem actual83 (r : LabelGraph.Row) (hr : r ∈ rows83) : r ∈ blockRows := by
  rw [src83] at hr
  exact chunk1664 (mem_slice rfl hr)

private theorem src84 : rows84 = (r001664.drop 52).take 25 := by decide +kernel
theorem actual84 (r : LabelGraph.Row) (hr : r ∈ rows84) : r ∈ blockRows := by
  rw [src84] at hr
  exact chunk1664 (mem_slice rfl hr)

private theorem src3417 : rows3417 = (r054016.drop 57).take 25 := by decide +kernel
theorem actual3417 (r : LabelGraph.Row) (hr : r ∈ rows3417) : r ∈ blockRows := by
  rw [src3417] at hr
  exact chunk54016 (mem_slice rfl hr)

private theorem src3418 : rows3418 = (r054016.drop 82).take 25 := by decide +kernel
theorem actual3418 (r : LabelGraph.Row) (hr : r ∈ rows3418) : r ∈ blockRows := by
  rw [src3418] at hr
  exact chunk54016 (mem_slice rfl hr)

private theorem src3419 : rows3419 = (r054016.drop 107).take 21 ++ (r054144.drop 0).take 4 := by decide +kernel
theorem actual3419 (r : LabelGraph.Row) (hr : r ∈ rows3419) : r ∈ blockRows := by
  rw [src3419] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk54016 (mem_slice rfl h)) (fun h => chunk54144 (mem_slice rfl h))

private theorem src3420 : rows3420 = (r054144.drop 4).take 25 := by decide +kernel
theorem actual3420 (r : LabelGraph.Row) (hr : r ∈ rows3420) : r ∈ blockRows := by
  rw [src3420] at hr
  exact chunk54144 (mem_slice rfl hr)

private theorem src3421 : rows3421 = (r054144.drop 29).take 25 := by decide +kernel
theorem actual3421 (r : LabelGraph.Row) (hr : r ∈ rows3421) : r ∈ blockRows := by
  rw [src3421] at hr
  exact chunk54144 (mem_slice rfl hr)

private theorem src3422 : rows3422 = (r054144.drop 54).take 25 := by decide +kernel
theorem actual3422 (r : LabelGraph.Row) (hr : r ∈ rows3422) : r ∈ blockRows := by
  rw [src3422] at hr
  exact chunk54144 (mem_slice rfl hr)

private theorem src3423 : rows3423 = (r054144.drop 79).take 17 := by decide +kernel
theorem actual3423 (r : LabelGraph.Row) (hr : r ∈ rows3423) : r ∈ blockRows := by
  rw [src3423] at hr
  exact chunk54144 (mem_slice rfl hr)

private theorem src3424 : rows3424 = (r054144.drop 96).take 17 := by decide +kernel
theorem actual3424 (r : LabelGraph.Row) (hr : r ∈ rows3424) : r ∈ blockRows := by
  rw [src3424] at hr
  exact chunk54144 (mem_slice rfl hr)

private theorem src3425 : rows3425 = (r054144.drop 113).take 15 ++ (r054272.drop 0).take 2 := by decide +kernel
theorem actual3425 (r : LabelGraph.Row) (hr : r ∈ rows3425) : r ∈ blockRows := by
  rw [src3425] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk54144 (mem_slice rfl h)) (fun h => chunk54272 (mem_slice rfl h))

private theorem src3426 : rows3426 = (r054272.drop 2).take 17 := by decide +kernel
theorem actual3426 (r : LabelGraph.Row) (hr : r ∈ rows3426) : r ∈ blockRows := by
  rw [src3426] at hr
  exact chunk54272 (mem_slice rfl hr)

private theorem src3427 : rows3427 = (r054272.drop 19).take 17 := by decide +kernel
theorem actual3427 (r : LabelGraph.Row) (hr : r ∈ rows3427) : r ∈ blockRows := by
  rw [src3427] at hr
  exact chunk54272 (mem_slice rfl hr)

private theorem src3428 : rows3428 = (r054272.drop 36).take 17 := by decide +kernel
theorem actual3428 (r : LabelGraph.Row) (hr : r ∈ rows3428) : r ∈ blockRows := by
  rw [src3428] at hr
  exact chunk54272 (mem_slice rfl hr)

private theorem src3429 : rows3429 = (r054272.drop 53).take 17 := by decide +kernel
theorem actual3429 (r : LabelGraph.Row) (hr : r ∈ rows3429) : r ∈ blockRows := by
  rw [src3429] at hr
  exact chunk54272 (mem_slice rfl hr)

private theorem src3430 : rows3430 = (r054272.drop 70).take 17 := by decide +kernel
theorem actual3430 (r : LabelGraph.Row) (hr : r ∈ rows3430) : r ∈ blockRows := by
  rw [src3430] at hr
  exact chunk54272 (mem_slice rfl hr)

private theorem src3431 : rows3431 = (r054272.drop 87).take 17 := by decide +kernel
theorem actual3431 (r : LabelGraph.Row) (hr : r ∈ rows3431) : r ∈ blockRows := by
  rw [src3431] at hr
  exact chunk54272 (mem_slice rfl hr)

private theorem src3432 : rows3432 = (r054272.drop 104).take 17 := by decide +kernel
theorem actual3432 (r : LabelGraph.Row) (hr : r ∈ rows3432) : r ∈ blockRows := by
  rw [src3432] at hr
  exact chunk54272 (mem_slice rfl hr)

private theorem src3433 : rows3433 = (r054272.drop 121).take 7 ++ (r054400.drop 0).take 10 := by decide +kernel
theorem actual3433 (r : LabelGraph.Row) (hr : r ∈ rows3433) : r ∈ blockRows := by
  rw [src3433] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk54272 (mem_slice rfl h)) (fun h => chunk54400 (mem_slice rfl h))

private theorem src3434 : rows3434 = (r054400.drop 10).take 17 := by decide +kernel
theorem actual3434 (r : LabelGraph.Row) (hr : r ∈ rows3434) : r ∈ blockRows := by
  rw [src3434] at hr
  exact chunk54400 (mem_slice rfl hr)

private theorem src3435 : rows3435 = (r054400.drop 27).take 9 := by decide +kernel
theorem actual3435 (r : LabelGraph.Row) (hr : r ∈ rows3435) : r ∈ blockRows := by
  rw [src3435] at hr
  exact chunk54400 (mem_slice rfl hr)

private theorem src3436 : rows3436 = (r054400.drop 36).take 25 := by decide +kernel
theorem actual3436 (r : LabelGraph.Row) (hr : r ∈ rows3436) : r ∈ blockRows := by
  rw [src3436] at hr
  exact chunk54400 (mem_slice rfl hr)

theorem refl65 : ∀ r ∈ rows65, ∃ q ∈ rows3436, MirrorRow r q :=
  reflectRow_reached rows65 rows3436 (by decide +kernel)

theorem refl66 : ∀ r ∈ rows66, ∃ q ∈ rows3435, MirrorRow r q :=
  reflectRow_reached rows66 rows3435 (by decide +kernel)

theorem refl67 : ∀ r ∈ rows67, ∃ q ∈ rows3434, MirrorRow r q :=
  reflectRow_reached rows67 rows3434 (by decide +kernel)

theorem refl68 : ∀ r ∈ rows68, ∃ q ∈ rows3433, MirrorRow r q :=
  reflectRow_reached rows68 rows3433 (by decide +kernel)

theorem refl69 : ∀ r ∈ rows69, ∃ q ∈ rows3432, MirrorRow r q :=
  reflectRow_reached rows69 rows3432 (by decide +kernel)

theorem refl70 : ∀ r ∈ rows70, ∃ q ∈ rows3431, MirrorRow r q :=
  reflectRow_reached rows70 rows3431 (by decide +kernel)

theorem refl71 : ∀ r ∈ rows71, ∃ q ∈ rows3430, MirrorRow r q :=
  reflectRow_reached rows71 rows3430 (by decide +kernel)

theorem refl72 : ∀ r ∈ rows72, ∃ q ∈ rows3429, MirrorRow r q :=
  reflectRow_reached rows72 rows3429 (by decide +kernel)

theorem refl73 : ∀ r ∈ rows73, ∃ q ∈ rows3428, MirrorRow r q :=
  reflectRow_reached rows73 rows3428 (by decide +kernel)

theorem refl74 : ∀ r ∈ rows74, ∃ q ∈ rows3427, MirrorRow r q :=
  reflectRow_reached rows74 rows3427 (by decide +kernel)

theorem refl75 : ∀ r ∈ rows75, ∃ q ∈ rows3426, MirrorRow r q :=
  reflectRow_reached rows75 rows3426 (by decide +kernel)

theorem refl76 : ∀ r ∈ rows76, ∃ q ∈ rows3425, MirrorRow r q :=
  reflectRow_reached rows76 rows3425 (by decide +kernel)

theorem refl77 : ∀ r ∈ rows77, ∃ q ∈ rows3424, MirrorRow r q :=
  reflectRow_reached rows77 rows3424 (by decide +kernel)

theorem refl78 : ∀ r ∈ rows78, ∃ q ∈ rows3423, MirrorRow r q :=
  reflectRow_reached rows78 rows3423 (by decide +kernel)

theorem refl79 : ∀ r ∈ rows79, ∃ q ∈ rows3422, MirrorRow r q :=
  reflectRow_reached rows79 rows3422 (by decide +kernel)

theorem refl80 : ∀ r ∈ rows80, ∃ q ∈ rows3421, MirrorRow r q :=
  reflectRow_reached rows80 rows3421 (by decide +kernel)

theorem refl81 : ∀ r ∈ rows81, ∃ q ∈ rows3420, MirrorRow r q :=
  reflectRow_reached rows81 rows3420 (by decide +kernel)

theorem refl82 : ∀ r ∈ rows82, ∃ q ∈ rows3419, MirrorRow r q :=
  reflectRow_reached rows82 rows3419 (by decide +kernel)

theorem refl83 : ∀ r ∈ rows83, ∃ q ∈ rows3418, MirrorRow r q :=
  reflectRow_reached rows83 rows3418 (by decide +kernel)

theorem refl84 : ∀ r ∈ rows84, ∃ q ∈ rows3417, MirrorRow r q :=
  reflectRow_reached rows84 rows3417 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair65 : RangePair 65 66 :=
  onePair 65 (pair_covered ret_all_complete scope ranks65 linked (by decide +kernel) 65 22 (by decide)
    rows65 rows3436 actual65 actual3436 refl65 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check65))

private theorem pair66 : RangePair 66 67 :=
  onePair 66 (pair_covered ret_all_complete scope ranks66 linked (by decide +kernel) 66 22 (by decide)
    rows66 rows3435 actual66 actual3435 refl66 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check66))

private theorem pair67 : RangePair 67 68 :=
  onePair 67 (pair_covered ret_all_complete scope ranks67 linked (by decide +kernel) 67 22 (by decide)
    rows67 rows3434 actual67 actual3434 refl67 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check67))

private theorem pair68 : RangePair 68 69 :=
  onePair 68 (pair_covered ret_all_complete scope ranks68 linked (by decide +kernel) 68 22 (by decide)
    rows68 rows3433 actual68 actual3433 refl68 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check68))

private theorem pair69 : RangePair 69 70 :=
  onePair 69 (pair_covered ret_all_complete scope ranks69 linked (by decide +kernel) 69 22 (by decide)
    rows69 rows3432 actual69 actual3432 refl69 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check69))

private theorem pair70 : RangePair 70 71 :=
  onePair 70 (pair_covered ret_all_complete scope ranks70 linked (by decide +kernel) 70 22 (by decide)
    rows70 rows3431 actual70 actual3431 refl70 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check70))

private theorem pair71 : RangePair 71 72 :=
  onePair 71 (pair_covered ret_all_complete scope ranks71 linked (by decide +kernel) 71 22 (by decide)
    rows71 rows3430 actual71 actual3430 refl71 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check71))

private theorem pair72 : RangePair 72 73 :=
  onePair 72 (pair_covered ret_all_complete scope ranks72 linked (by decide +kernel) 72 22 (by decide)
    rows72 rows3429 actual72 actual3429 refl72 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check72))

private theorem pair73 : RangePair 73 74 :=
  onePair 73 (pair_covered ret_all_complete scope ranks73 linked (by decide +kernel) 73 22 (by decide)
    rows73 rows3428 actual73 actual3428 refl73 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check73))

private theorem pair74 : RangePair 74 75 :=
  onePair 74 (pair_covered ret_all_complete scope ranks74 linked (by decide +kernel) 74 22 (by decide)
    rows74 rows3427 actual74 actual3427 refl74 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check74))

private theorem pair75 : RangePair 75 76 :=
  onePair 75 (pair_covered ret_all_complete scope ranks75 linked (by decide +kernel) 75 22 (by decide)
    rows75 rows3426 actual75 actual3426 refl75 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check75))

private theorem pair76 : RangePair 76 77 :=
  onePair 76 (pair_covered ret_all_complete scope ranks76 linked (by decide +kernel) 76 22 (by decide)
    rows76 rows3425 actual76 actual3425 refl76 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check76))

private theorem pair77 : RangePair 77 78 :=
  onePair 77 (pair_covered ret_all_complete scope ranks77 linked (by decide +kernel) 77 22 (by decide)
    rows77 rows3424 actual77 actual3424 refl77 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check77))

private theorem pair78 : RangePair 78 79 :=
  onePair 78 (pair_covered ret_all_complete scope ranks78 linked (by decide +kernel) 78 22 (by decide)
    rows78 rows3423 actual78 actual3423 refl78 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check78))

private theorem pair79 : RangePair 79 80 :=
  onePair 79 (pair_covered ret_all_complete scope ranks79 linked (by decide +kernel) 79 22 (by decide)
    rows79 rows3422 actual79 actual3422 refl79 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check79))

private theorem pair80 : RangePair 80 81 :=
  onePair 80 (pair_covered ret_all_complete scope ranks80 linked (by decide +kernel) 80 22 (by decide)
    rows80 rows3421 actual80 actual3421 refl80 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check80))

private theorem pair81 : RangePair 81 82 :=
  onePair 81 (pair_covered ret_all_complete scope ranks81 linked (by decide +kernel) 81 22 (by decide)
    rows81 rows3420 actual81 actual3420 refl81 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check81))

private theorem pair82 : RangePair 82 83 :=
  onePair 82 (pair_covered ret_all_complete scope ranks82 linked (by decide +kernel) 82 22 (by decide)
    rows82 rows3419 actual82 actual3419 refl82 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check82))

private theorem pair83 : RangePair 83 84 :=
  onePair 83 (pair_covered ret_all_complete scope ranks83 linked (by decide +kernel) 83 22 (by decide)
    rows83 rows3418 actual83 actual3418 refl83 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check83))

private theorem pair84 : RangePair 84 85 :=
  onePair 84 (pair_covered ret_all_complete scope ranks84 linked (by decide +kernel) 84 22 (by decide)
    rows84 rows3417 actual84 actual3417 refl84 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check84))

theorem complete : RangePair 65 85 := 
  (joinPair (joinPair (joinPair (joinPair pair65 pair66) (joinPair pair67 (joinPair pair68 pair69))) (joinPair (joinPair pair70 pair71) (joinPair pair72 (joinPair pair73 pair74)))) (joinPair (joinPair (joinPair pair75 pair76) (joinPair pair77 (joinPair pair78 pair79))) (joinPair (joinPair pair80 pair81) (joinPair pair82 (joinPair pair83 pair84)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0065_0085
