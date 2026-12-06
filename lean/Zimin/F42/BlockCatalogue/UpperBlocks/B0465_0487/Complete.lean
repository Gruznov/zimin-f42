import Zimin.F42.BlockCatalogue.UpperBlocks.B0465_0487.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0465_0487
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk9472 {r : LabelGraph.Row} (h : r ∈ r009472) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk9600 {r : LabelGraph.Row} (h : r ∈ r009600) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk9728 {r : LabelGraph.Row} (h : r ∈ r009728) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk45952 {r : LabelGraph.Row} (h : r ∈ r045952) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk46080 {r : LabelGraph.Row} (h : r ∈ r046080) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk46208 {r : LabelGraph.Row} (h : r ∈ r046208) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src465 : rows465 = (r009472.drop 11).take 15 := by decide +kernel
theorem actual465 (r : LabelGraph.Row) (hr : r ∈ rows465) : r ∈ blockRows := by
  rw [src465] at hr
  exact chunk9472 (mem_slice rfl hr)

private theorem src466 : rows466 = (r009472.drop 26).take 15 := by decide +kernel
theorem actual466 (r : LabelGraph.Row) (hr : r ∈ rows466) : r ∈ blockRows := by
  rw [src466] at hr
  exact chunk9472 (mem_slice rfl hr)

private theorem src467 : rows467 = (r009472.drop 41).take 11 := by decide +kernel
theorem actual467 (r : LabelGraph.Row) (hr : r ∈ rows467) : r ∈ blockRows := by
  rw [src467] at hr
  exact chunk9472 (mem_slice rfl hr)

private theorem src468 : rows468 = (r009472.drop 52).take 15 := by decide +kernel
theorem actual468 (r : LabelGraph.Row) (hr : r ∈ rows468) : r ∈ blockRows := by
  rw [src468] at hr
  exact chunk9472 (mem_slice rfl hr)

private theorem src469 : rows469 = (r009472.drop 67).take 18 := by decide +kernel
theorem actual469 (r : LabelGraph.Row) (hr : r ∈ rows469) : r ∈ blockRows := by
  rw [src469] at hr
  exact chunk9472 (mem_slice rfl hr)

private theorem src470 : rows470 = (r009472.drop 85).take 12 := by decide +kernel
theorem actual470 (r : LabelGraph.Row) (hr : r ∈ rows470) : r ∈ blockRows := by
  rw [src470] at hr
  exact chunk9472 (mem_slice rfl hr)

private theorem src471 : rows471 = (r009472.drop 97).take 15 := by decide +kernel
theorem actual471 (r : LabelGraph.Row) (hr : r ∈ rows471) : r ∈ blockRows := by
  rw [src471] at hr
  exact chunk9472 (mem_slice rfl hr)

private theorem src472 : rows472 = (r009472.drop 112).take 16 ++ (r009600.drop 0).take 2 := by decide +kernel
theorem actual472 (r : LabelGraph.Row) (hr : r ∈ rows472) : r ∈ blockRows := by
  rw [src472] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk9472 (mem_slice rfl h)) (fun h => chunk9600 (mem_slice rfl h))

private theorem src473 : rows473 = (r009600.drop 2).take 12 := by decide +kernel
theorem actual473 (r : LabelGraph.Row) (hr : r ∈ rows473) : r ∈ blockRows := by
  rw [src473] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src474 : rows474 = (r009600.drop 14).take 11 := by decide +kernel
theorem actual474 (r : LabelGraph.Row) (hr : r ∈ rows474) : r ∈ blockRows := by
  rw [src474] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src475 : rows475 = (r009600.drop 25).take 15 := by decide +kernel
theorem actual475 (r : LabelGraph.Row) (hr : r ∈ rows475) : r ∈ blockRows := by
  rw [src475] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src476 : rows476 = (r009600.drop 40).take 15 := by decide +kernel
theorem actual476 (r : LabelGraph.Row) (hr : r ∈ rows476) : r ∈ blockRows := by
  rw [src476] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src477 : rows477 = (r009600.drop 55).take 11 := by decide +kernel
theorem actual477 (r : LabelGraph.Row) (hr : r ∈ rows477) : r ∈ blockRows := by
  rw [src477] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src478 : rows478 = (r009600.drop 66).take 15 := by decide +kernel
theorem actual478 (r : LabelGraph.Row) (hr : r ∈ rows478) : r ∈ blockRows := by
  rw [src478] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src479 : rows479 = (r009600.drop 81).take 18 := by decide +kernel
theorem actual479 (r : LabelGraph.Row) (hr : r ∈ rows479) : r ∈ blockRows := by
  rw [src479] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src480 : rows480 = (r009600.drop 99).take 12 := by decide +kernel
theorem actual480 (r : LabelGraph.Row) (hr : r ∈ rows480) : r ∈ blockRows := by
  rw [src480] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src481 : rows481 = (r009600.drop 111).take 15 := by decide +kernel
theorem actual481 (r : LabelGraph.Row) (hr : r ∈ rows481) : r ∈ blockRows := by
  rw [src481] at hr
  exact chunk9600 (mem_slice rfl hr)

private theorem src482 : rows482 = (r009600.drop 126).take 2 ++ (r009728.drop 0).take 16 := by decide +kernel
theorem actual482 (r : LabelGraph.Row) (hr : r ∈ rows482) : r ∈ blockRows := by
  rw [src482] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk9600 (mem_slice rfl h)) (fun h => chunk9728 (mem_slice rfl h))

private theorem src483 : rows483 = (r009728.drop 16).take 12 := by decide +kernel
theorem actual483 (r : LabelGraph.Row) (hr : r ∈ rows483) : r ∈ blockRows := by
  rw [src483] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src484 : rows484 = (r009728.drop 28).take 11 := by decide +kernel
theorem actual484 (r : LabelGraph.Row) (hr : r ∈ rows484) : r ∈ blockRows := by
  rw [src484] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src485 : rows485 = (r009728.drop 39).take 15 := by decide +kernel
theorem actual485 (r : LabelGraph.Row) (hr : r ∈ rows485) : r ∈ blockRows := by
  rw [src485] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src486 : rows486 = (r009728.drop 54).take 7 := by decide +kernel
theorem actual486 (r : LabelGraph.Row) (hr : r ∈ rows486) : r ∈ blockRows := by
  rw [src486] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src3015 : rows3015 = (r045952.drop 73).take 7 := by decide +kernel
theorem actual3015 (r : LabelGraph.Row) (hr : r ∈ rows3015) : r ∈ blockRows := by
  rw [src3015] at hr
  exact chunk45952 (mem_slice rfl hr)

private theorem src3016 : rows3016 = (r045952.drop 80).take 15 := by decide +kernel
theorem actual3016 (r : LabelGraph.Row) (hr : r ∈ rows3016) : r ∈ blockRows := by
  rw [src3016] at hr
  exact chunk45952 (mem_slice rfl hr)

private theorem src3017 : rows3017 = (r045952.drop 95).take 11 := by decide +kernel
theorem actual3017 (r : LabelGraph.Row) (hr : r ∈ rows3017) : r ∈ blockRows := by
  rw [src3017] at hr
  exact chunk45952 (mem_slice rfl hr)

private theorem src3018 : rows3018 = (r045952.drop 106).take 12 := by decide +kernel
theorem actual3018 (r : LabelGraph.Row) (hr : r ∈ rows3018) : r ∈ blockRows := by
  rw [src3018] at hr
  exact chunk45952 (mem_slice rfl hr)

private theorem src3019 : rows3019 = (r045952.drop 118).take 10 ++ (r046080.drop 0).take 8 := by decide +kernel
theorem actual3019 (r : LabelGraph.Row) (hr : r ∈ rows3019) : r ∈ blockRows := by
  rw [src3019] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45952 (mem_slice rfl h)) (fun h => chunk46080 (mem_slice rfl h))

private theorem src3020 : rows3020 = (r046080.drop 8).take 15 := by decide +kernel
theorem actual3020 (r : LabelGraph.Row) (hr : r ∈ rows3020) : r ∈ blockRows := by
  rw [src3020] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3021 : rows3021 = (r046080.drop 23).take 12 := by decide +kernel
theorem actual3021 (r : LabelGraph.Row) (hr : r ∈ rows3021) : r ∈ blockRows := by
  rw [src3021] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3022 : rows3022 = (r046080.drop 35).take 18 := by decide +kernel
theorem actual3022 (r : LabelGraph.Row) (hr : r ∈ rows3022) : r ∈ blockRows := by
  rw [src3022] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3023 : rows3023 = (r046080.drop 53).take 15 := by decide +kernel
theorem actual3023 (r : LabelGraph.Row) (hr : r ∈ rows3023) : r ∈ blockRows := by
  rw [src3023] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3024 : rows3024 = (r046080.drop 68).take 11 := by decide +kernel
theorem actual3024 (r : LabelGraph.Row) (hr : r ∈ rows3024) : r ∈ blockRows := by
  rw [src3024] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3025 : rows3025 = (r046080.drop 79).take 15 := by decide +kernel
theorem actual3025 (r : LabelGraph.Row) (hr : r ∈ rows3025) : r ∈ blockRows := by
  rw [src3025] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3026 : rows3026 = (r046080.drop 94).take 15 := by decide +kernel
theorem actual3026 (r : LabelGraph.Row) (hr : r ∈ rows3026) : r ∈ blockRows := by
  rw [src3026] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3027 : rows3027 = (r046080.drop 109).take 11 := by decide +kernel
theorem actual3027 (r : LabelGraph.Row) (hr : r ∈ rows3027) : r ∈ blockRows := by
  rw [src3027] at hr
  exact chunk46080 (mem_slice rfl hr)

private theorem src3028 : rows3028 = (r046080.drop 120).take 8 ++ (r046208.drop 0).take 4 := by decide +kernel
theorem actual3028 (r : LabelGraph.Row) (hr : r ∈ rows3028) : r ∈ blockRows := by
  rw [src3028] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk46080 (mem_slice rfl h)) (fun h => chunk46208 (mem_slice rfl h))

private theorem src3029 : rows3029 = (r046208.drop 4).take 18 := by decide +kernel
theorem actual3029 (r : LabelGraph.Row) (hr : r ∈ rows3029) : r ∈ blockRows := by
  rw [src3029] at hr
  exact chunk46208 (mem_slice rfl hr)

private theorem src3030 : rows3030 = (r046208.drop 22).take 15 := by decide +kernel
theorem actual3030 (r : LabelGraph.Row) (hr : r ∈ rows3030) : r ∈ blockRows := by
  rw [src3030] at hr
  exact chunk46208 (mem_slice rfl hr)

private theorem src3031 : rows3031 = (r046208.drop 37).take 12 := by decide +kernel
theorem actual3031 (r : LabelGraph.Row) (hr : r ∈ rows3031) : r ∈ blockRows := by
  rw [src3031] at hr
  exact chunk46208 (mem_slice rfl hr)

private theorem src3032 : rows3032 = (r046208.drop 49).take 18 := by decide +kernel
theorem actual3032 (r : LabelGraph.Row) (hr : r ∈ rows3032) : r ∈ blockRows := by
  rw [src3032] at hr
  exact chunk46208 (mem_slice rfl hr)

private theorem src3033 : rows3033 = (r046208.drop 67).take 15 := by decide +kernel
theorem actual3033 (r : LabelGraph.Row) (hr : r ∈ rows3033) : r ∈ blockRows := by
  rw [src3033] at hr
  exact chunk46208 (mem_slice rfl hr)

private theorem src3034 : rows3034 = (r046208.drop 82).take 11 := by decide +kernel
theorem actual3034 (r : LabelGraph.Row) (hr : r ∈ rows3034) : r ∈ blockRows := by
  rw [src3034] at hr
  exact chunk46208 (mem_slice rfl hr)

private theorem src3035 : rows3035 = (r046208.drop 93).take 15 := by decide +kernel
theorem actual3035 (r : LabelGraph.Row) (hr : r ∈ rows3035) : r ∈ blockRows := by
  rw [src3035] at hr
  exact chunk46208 (mem_slice rfl hr)

private theorem src3036 : rows3036 = (r046208.drop 108).take 15 := by decide +kernel
theorem actual3036 (r : LabelGraph.Row) (hr : r ∈ rows3036) : r ∈ blockRows := by
  rw [src3036] at hr
  exact chunk46208 (mem_slice rfl hr)

theorem refl465 : ∀ r ∈ rows465, ∃ q ∈ rows3036, MirrorRow r q :=
  reflectRow_reached rows465 rows3036 (by decide +kernel)

theorem refl466 : ∀ r ∈ rows466, ∃ q ∈ rows3035, MirrorRow r q :=
  reflectRow_reached rows466 rows3035 (by decide +kernel)

theorem refl467 : ∀ r ∈ rows467, ∃ q ∈ rows3034, MirrorRow r q :=
  reflectRow_reached rows467 rows3034 (by decide +kernel)

theorem refl468 : ∀ r ∈ rows468, ∃ q ∈ rows3033, MirrorRow r q :=
  reflectRow_reached rows468 rows3033 (by decide +kernel)

theorem refl469 : ∀ r ∈ rows469, ∃ q ∈ rows3032, MirrorRow r q :=
  reflectRow_reached rows469 rows3032 (by decide +kernel)

theorem refl470 : ∀ r ∈ rows470, ∃ q ∈ rows3031, MirrorRow r q :=
  reflectRow_reached rows470 rows3031 (by decide +kernel)

theorem refl471 : ∀ r ∈ rows471, ∃ q ∈ rows3030, MirrorRow r q :=
  reflectRow_reached rows471 rows3030 (by decide +kernel)

theorem refl472 : ∀ r ∈ rows472, ∃ q ∈ rows3029, MirrorRow r q :=
  reflectRow_reached rows472 rows3029 (by decide +kernel)

theorem refl473 : ∀ r ∈ rows473, ∃ q ∈ rows3028, MirrorRow r q :=
  reflectRow_reached rows473 rows3028 (by decide +kernel)

theorem refl474 : ∀ r ∈ rows474, ∃ q ∈ rows3027, MirrorRow r q :=
  reflectRow_reached rows474 rows3027 (by decide +kernel)

theorem refl475 : ∀ r ∈ rows475, ∃ q ∈ rows3026, MirrorRow r q :=
  reflectRow_reached rows475 rows3026 (by decide +kernel)

theorem refl476 : ∀ r ∈ rows476, ∃ q ∈ rows3025, MirrorRow r q :=
  reflectRow_reached rows476 rows3025 (by decide +kernel)

theorem refl477 : ∀ r ∈ rows477, ∃ q ∈ rows3024, MirrorRow r q :=
  reflectRow_reached rows477 rows3024 (by decide +kernel)

theorem refl478 : ∀ r ∈ rows478, ∃ q ∈ rows3023, MirrorRow r q :=
  reflectRow_reached rows478 rows3023 (by decide +kernel)

theorem refl479 : ∀ r ∈ rows479, ∃ q ∈ rows3022, MirrorRow r q :=
  reflectRow_reached rows479 rows3022 (by decide +kernel)

theorem refl480 : ∀ r ∈ rows480, ∃ q ∈ rows3021, MirrorRow r q :=
  reflectRow_reached rows480 rows3021 (by decide +kernel)

theorem refl481 : ∀ r ∈ rows481, ∃ q ∈ rows3020, MirrorRow r q :=
  reflectRow_reached rows481 rows3020 (by decide +kernel)

theorem refl482 : ∀ r ∈ rows482, ∃ q ∈ rows3019, MirrorRow r q :=
  reflectRow_reached rows482 rows3019 (by decide +kernel)

theorem refl483 : ∀ r ∈ rows483, ∃ q ∈ rows3018, MirrorRow r q :=
  reflectRow_reached rows483 rows3018 (by decide +kernel)

theorem refl484 : ∀ r ∈ rows484, ∃ q ∈ rows3017, MirrorRow r q :=
  reflectRow_reached rows484 rows3017 (by decide +kernel)

theorem refl485 : ∀ r ∈ rows485, ∃ q ∈ rows3016, MirrorRow r q :=
  reflectRow_reached rows485 rows3016 (by decide +kernel)

theorem refl486 : ∀ r ∈ rows486, ∃ q ∈ rows3015, MirrorRow r q :=
  reflectRow_reached rows486 rows3015 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair465 : RangePair 465 466 :=
  onePair 465 (pair_covered ret_all_complete scope ranks465 linked (by decide +kernel) 465 22 (by decide)
    rows465 rows3036 actual465 actual3036 refl465 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check465))

private theorem pair466 : RangePair 466 467 :=
  onePair 466 (pair_covered ret_all_complete scope ranks466 linked (by decide +kernel) 466 22 (by decide)
    rows466 rows3035 actual466 actual3035 refl466 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check466))

private theorem pair467 : RangePair 467 468 :=
  onePair 467 (pair_covered ret_all_complete scope ranks467 linked (by decide +kernel) 467 22 (by decide)
    rows467 rows3034 actual467 actual3034 refl467 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check467))

private theorem pair468 : RangePair 468 469 :=
  onePair 468 (pair_covered ret_all_complete scope ranks468 linked (by decide +kernel) 468 22 (by decide)
    rows468 rows3033 actual468 actual3033 refl468 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check468))

private theorem pair469 : RangePair 469 470 :=
  onePair 469 (pair_covered ret_all_complete scope ranks469 linked (by decide +kernel) 469 22 (by decide)
    rows469 rows3032 actual469 actual3032 refl469 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check469))

private theorem pair470 : RangePair 470 471 :=
  onePair 470 (pair_covered ret_all_complete scope ranks470 linked (by decide +kernel) 470 22 (by decide)
    rows470 rows3031 actual470 actual3031 refl470 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check470))

private theorem pair471 : RangePair 471 472 :=
  onePair 471 (pair_covered ret_all_complete scope ranks471 linked (by decide +kernel) 471 22 (by decide)
    rows471 rows3030 actual471 actual3030 refl471 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check471))

private theorem pair472 : RangePair 472 473 :=
  onePair 472 (pair_covered ret_all_complete scope ranks472 linked (by decide +kernel) 472 22 (by decide)
    rows472 rows3029 actual472 actual3029 refl472 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check472))

private theorem pair473 : RangePair 473 474 :=
  onePair 473 (pair_covered ret_all_complete scope ranks473 linked (by decide +kernel) 473 22 (by decide)
    rows473 rows3028 actual473 actual3028 refl473 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check473))

private theorem pair474 : RangePair 474 475 :=
  onePair 474 (pair_covered ret_all_complete scope ranks474 linked (by decide +kernel) 474 22 (by decide)
    rows474 rows3027 actual474 actual3027 refl474 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check474))

private theorem pair475 : RangePair 475 476 :=
  onePair 475 (pair_covered ret_all_complete scope ranks475 linked (by decide +kernel) 475 22 (by decide)
    rows475 rows3026 actual475 actual3026 refl475 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check475))

private theorem pair476 : RangePair 476 477 :=
  onePair 476 (pair_covered ret_all_complete scope ranks476 linked (by decide +kernel) 476 22 (by decide)
    rows476 rows3025 actual476 actual3025 refl476 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check476))

private theorem pair477 : RangePair 477 478 :=
  onePair 477 (pair_covered ret_all_complete scope ranks477 linked (by decide +kernel) 477 22 (by decide)
    rows477 rows3024 actual477 actual3024 refl477 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check477))

private theorem pair478 : RangePair 478 479 :=
  onePair 478 (pair_covered ret_all_complete scope ranks478 linked (by decide +kernel) 478 22 (by decide)
    rows478 rows3023 actual478 actual3023 refl478 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check478))

private theorem pair479 : RangePair 479 480 :=
  onePair 479 (pair_covered ret_all_complete scope ranks479 linked (by decide +kernel) 479 22 (by decide)
    rows479 rows3022 actual479 actual3022 refl479 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check479))

private theorem pair480 : RangePair 480 481 :=
  onePair 480 (pair_covered ret_all_complete scope ranks480 linked (by decide +kernel) 480 22 (by decide)
    rows480 rows3021 actual480 actual3021 refl480 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check480))

private theorem pair481 : RangePair 481 482 :=
  onePair 481 (pair_covered ret_all_complete scope ranks481 linked (by decide +kernel) 481 22 (by decide)
    rows481 rows3020 actual481 actual3020 refl481 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check481))

private theorem pair482 : RangePair 482 483 :=
  onePair 482 (pair_covered ret_all_complete scope ranks482 linked (by decide +kernel) 482 22 (by decide)
    rows482 rows3019 actual482 actual3019 refl482 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check482))

private theorem pair483 : RangePair 483 484 :=
  onePair 483 (pair_covered ret_all_complete scope ranks483 linked (by decide +kernel) 483 22 (by decide)
    rows483 rows3018 actual483 actual3018 refl483 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check483))

private theorem pair484 : RangePair 484 485 :=
  onePair 484 (pair_covered ret_all_complete scope ranks484 linked (by decide +kernel) 484 22 (by decide)
    rows484 rows3017 actual484 actual3017 refl484 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check484))

private theorem pair485 : RangePair 485 486 :=
  onePair 485 (pair_covered ret_all_complete scope ranks485 linked (by decide +kernel) 485 22 (by decide)
    rows485 rows3016 actual485 actual3016 refl485 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check485))

private theorem pair486 : RangePair 486 487 :=
  onePair 486 (pair_covered ret_all_complete scope ranks486 linked (by decide +kernel) 486 22 (by decide)
    rows486 rows3015 actual486 actual3015 refl486 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check486))

theorem complete : RangePair 465 487 := 
  (joinPair (joinPair (joinPair (joinPair pair465 pair466) (joinPair pair467 (joinPair pair468 pair469))) (joinPair (joinPair pair470 (joinPair pair471 pair472)) (joinPair pair473 (joinPair pair474 pair475)))) (joinPair (joinPair (joinPair pair476 pair477) (joinPair pair478 (joinPair pair479 pair480))) (joinPair (joinPair pair481 (joinPair pair482 pair483)) (joinPair pair484 (joinPair pair485 pair486)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0465_0487
