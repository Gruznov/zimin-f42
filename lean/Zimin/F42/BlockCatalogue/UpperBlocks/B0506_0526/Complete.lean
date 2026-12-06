import Zimin.F42.BlockCatalogue.UpperBlocks.B0506_0526.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0506_0526
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk9984 {r : LabelGraph.Row} (h : r ∈ r009984) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk10112 {r : LabelGraph.Row} (h : r ∈ r010112) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk10240 {r : LabelGraph.Row} (h : r ∈ r010240) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk45440 {r : LabelGraph.Row} (h : r ∈ r045440) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk45568 {r : LabelGraph.Row} (h : r ∈ r045568) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk45696 {r : LabelGraph.Row} (h : r ∈ r045696) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src506 : rows506 = (r009984.drop 80).take 15 := by decide +kernel
theorem actual506 (r : LabelGraph.Row) (hr : r ∈ rows506) : r ∈ blockRows := by
  rw [src506] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src507 : rows507 = (r009984.drop 95).take 15 := by decide +kernel
theorem actual507 (r : LabelGraph.Row) (hr : r ∈ rows507) : r ∈ blockRows := by
  rw [src507] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src508 : rows508 = (r009984.drop 110).take 15 := by decide +kernel
theorem actual508 (r : LabelGraph.Row) (hr : r ∈ rows508) : r ∈ blockRows := by
  rw [src508] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src509 : rows509 = (r009984.drop 125).take 3 ++ (r010112.drop 0).take 12 := by decide +kernel
theorem actual509 (r : LabelGraph.Row) (hr : r ∈ rows509) : r ∈ blockRows := by
  rw [src509] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk9984 (mem_slice rfl h)) (fun h => chunk10112 (mem_slice rfl h))

private theorem src510 : rows510 = (r010112.drop 12).take 11 := by decide +kernel
theorem actual510 (r : LabelGraph.Row) (hr : r ∈ rows510) : r ∈ blockRows := by
  rw [src510] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src511 : rows511 = (r010112.drop 23).take 15 := by decide +kernel
theorem actual511 (r : LabelGraph.Row) (hr : r ∈ rows511) : r ∈ blockRows := by
  rw [src511] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src512 : rows512 = (r010112.drop 38).take 18 := by decide +kernel
theorem actual512 (r : LabelGraph.Row) (hr : r ∈ rows512) : r ∈ blockRows := by
  rw [src512] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src513 : rows513 = (r010112.drop 56).take 12 := by decide +kernel
theorem actual513 (r : LabelGraph.Row) (hr : r ∈ rows513) : r ∈ blockRows := by
  rw [src513] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src514 : rows514 = (r010112.drop 68).take 15 := by decide +kernel
theorem actual514 (r : LabelGraph.Row) (hr : r ∈ rows514) : r ∈ blockRows := by
  rw [src514] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src515 : rows515 = (r010112.drop 83).take 18 := by decide +kernel
theorem actual515 (r : LabelGraph.Row) (hr : r ∈ rows515) : r ∈ blockRows := by
  rw [src515] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src516 : rows516 = (r010112.drop 101).take 12 := by decide +kernel
theorem actual516 (r : LabelGraph.Row) (hr : r ∈ rows516) : r ∈ blockRows := by
  rw [src516] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src517 : rows517 = (r010112.drop 113).take 11 := by decide +kernel
theorem actual517 (r : LabelGraph.Row) (hr : r ∈ rows517) : r ∈ blockRows := by
  rw [src517] at hr
  exact chunk10112 (mem_slice rfl hr)

private theorem src518 : rows518 = (r010112.drop 124).take 4 ++ (r010240.drop 0).take 11 := by decide +kernel
theorem actual518 (r : LabelGraph.Row) (hr : r ∈ rows518) : r ∈ blockRows := by
  rw [src518] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk10112 (mem_slice rfl h)) (fun h => chunk10240 (mem_slice rfl h))

private theorem src519 : rows519 = (r010240.drop 11).take 15 := by decide +kernel
theorem actual519 (r : LabelGraph.Row) (hr : r ∈ rows519) : r ∈ blockRows := by
  rw [src519] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src520 : rows520 = (r010240.drop 26).take 11 := by decide +kernel
theorem actual520 (r : LabelGraph.Row) (hr : r ∈ rows520) : r ∈ blockRows := by
  rw [src520] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src521 : rows521 = (r010240.drop 37).take 15 := by decide +kernel
theorem actual521 (r : LabelGraph.Row) (hr : r ∈ rows521) : r ∈ blockRows := by
  rw [src521] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src522 : rows522 = (r010240.drop 52).take 18 := by decide +kernel
theorem actual522 (r : LabelGraph.Row) (hr : r ∈ rows522) : r ∈ blockRows := by
  rw [src522] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src523 : rows523 = (r010240.drop 70).take 12 := by decide +kernel
theorem actual523 (r : LabelGraph.Row) (hr : r ∈ rows523) : r ∈ blockRows := by
  rw [src523] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src524 : rows524 = (r010240.drop 82).take 15 := by decide +kernel
theorem actual524 (r : LabelGraph.Row) (hr : r ∈ rows524) : r ∈ blockRows := by
  rw [src524] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src525 : rows525 = (r010240.drop 97).take 18 := by decide +kernel
theorem actual525 (r : LabelGraph.Row) (hr : r ∈ rows525) : r ∈ blockRows := by
  rw [src525] at hr
  exact chunk10240 (mem_slice rfl hr)

private theorem src2976 : rows2976 = (r045440.drop 19).take 18 := by decide +kernel
theorem actual2976 (r : LabelGraph.Row) (hr : r ∈ rows2976) : r ∈ blockRows := by
  rw [src2976] at hr
  exact chunk45440 (mem_slice rfl hr)

private theorem src2977 : rows2977 = (r045440.drop 37).take 15 := by decide +kernel
theorem actual2977 (r : LabelGraph.Row) (hr : r ∈ rows2977) : r ∈ blockRows := by
  rw [src2977] at hr
  exact chunk45440 (mem_slice rfl hr)

private theorem src2978 : rows2978 = (r045440.drop 52).take 12 := by decide +kernel
theorem actual2978 (r : LabelGraph.Row) (hr : r ∈ rows2978) : r ∈ blockRows := by
  rw [src2978] at hr
  exact chunk45440 (mem_slice rfl hr)

private theorem src2979 : rows2979 = (r045440.drop 64).take 18 := by decide +kernel
theorem actual2979 (r : LabelGraph.Row) (hr : r ∈ rows2979) : r ∈ blockRows := by
  rw [src2979] at hr
  exact chunk45440 (mem_slice rfl hr)

private theorem src2980 : rows2980 = (r045440.drop 82).take 15 := by decide +kernel
theorem actual2980 (r : LabelGraph.Row) (hr : r ∈ rows2980) : r ∈ blockRows := by
  rw [src2980] at hr
  exact chunk45440 (mem_slice rfl hr)

private theorem src2981 : rows2981 = (r045440.drop 97).take 11 := by decide +kernel
theorem actual2981 (r : LabelGraph.Row) (hr : r ∈ rows2981) : r ∈ blockRows := by
  rw [src2981] at hr
  exact chunk45440 (mem_slice rfl hr)

private theorem src2982 : rows2982 = (r045440.drop 108).take 15 := by decide +kernel
theorem actual2982 (r : LabelGraph.Row) (hr : r ∈ rows2982) : r ∈ blockRows := by
  rw [src2982] at hr
  exact chunk45440 (mem_slice rfl hr)

private theorem src2983 : rows2983 = (r045440.drop 123).take 5 ++ (r045568.drop 0).take 10 := by decide +kernel
theorem actual2983 (r : LabelGraph.Row) (hr : r ∈ rows2983) : r ∈ blockRows := by
  rw [src2983] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45440 (mem_slice rfl h)) (fun h => chunk45568 (mem_slice rfl h))

private theorem src2984 : rows2984 = (r045568.drop 10).take 11 := by decide +kernel
theorem actual2984 (r : LabelGraph.Row) (hr : r ∈ rows2984) : r ∈ blockRows := by
  rw [src2984] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2985 : rows2985 = (r045568.drop 21).take 12 := by decide +kernel
theorem actual2985 (r : LabelGraph.Row) (hr : r ∈ rows2985) : r ∈ blockRows := by
  rw [src2985] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2986 : rows2986 = (r045568.drop 33).take 18 := by decide +kernel
theorem actual2986 (r : LabelGraph.Row) (hr : r ∈ rows2986) : r ∈ blockRows := by
  rw [src2986] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2987 : rows2987 = (r045568.drop 51).take 15 := by decide +kernel
theorem actual2987 (r : LabelGraph.Row) (hr : r ∈ rows2987) : r ∈ blockRows := by
  rw [src2987] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2988 : rows2988 = (r045568.drop 66).take 12 := by decide +kernel
theorem actual2988 (r : LabelGraph.Row) (hr : r ∈ rows2988) : r ∈ blockRows := by
  rw [src2988] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2989 : rows2989 = (r045568.drop 78).take 18 := by decide +kernel
theorem actual2989 (r : LabelGraph.Row) (hr : r ∈ rows2989) : r ∈ blockRows := by
  rw [src2989] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2990 : rows2990 = (r045568.drop 96).take 15 := by decide +kernel
theorem actual2990 (r : LabelGraph.Row) (hr : r ∈ rows2990) : r ∈ blockRows := by
  rw [src2990] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2991 : rows2991 = (r045568.drop 111).take 11 := by decide +kernel
theorem actual2991 (r : LabelGraph.Row) (hr : r ∈ rows2991) : r ∈ blockRows := by
  rw [src2991] at hr
  exact chunk45568 (mem_slice rfl hr)

private theorem src2992 : rows2992 = (r045568.drop 122).take 6 ++ (r045696.drop 0).take 9 := by decide +kernel
theorem actual2992 (r : LabelGraph.Row) (hr : r ∈ rows2992) : r ∈ blockRows := by
  rw [src2992] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45568 (mem_slice rfl h)) (fun h => chunk45696 (mem_slice rfl h))

private theorem src2993 : rows2993 = (r045696.drop 9).take 15 := by decide +kernel
theorem actual2993 (r : LabelGraph.Row) (hr : r ∈ rows2993) : r ∈ blockRows := by
  rw [src2993] at hr
  exact chunk45696 (mem_slice rfl hr)

private theorem src2994 : rows2994 = (r045696.drop 24).take 15 := by decide +kernel
theorem actual2994 (r : LabelGraph.Row) (hr : r ∈ rows2994) : r ∈ blockRows := by
  rw [src2994] at hr
  exact chunk45696 (mem_slice rfl hr)

private theorem src2995 : rows2995 = (r045696.drop 39).take 15 := by decide +kernel
theorem actual2995 (r : LabelGraph.Row) (hr : r ∈ rows2995) : r ∈ blockRows := by
  rw [src2995] at hr
  exact chunk45696 (mem_slice rfl hr)

theorem refl506 : ∀ r ∈ rows506, ∃ q ∈ rows2995, MirrorRow r q :=
  reflectRow_reached rows506 rows2995 (by decide +kernel)

theorem refl507 : ∀ r ∈ rows507, ∃ q ∈ rows2994, MirrorRow r q :=
  reflectRow_reached rows507 rows2994 (by decide +kernel)

theorem refl508 : ∀ r ∈ rows508, ∃ q ∈ rows2993, MirrorRow r q :=
  reflectRow_reached rows508 rows2993 (by decide +kernel)

theorem refl509 : ∀ r ∈ rows509, ∃ q ∈ rows2992, MirrorRow r q :=
  reflectRow_reached rows509 rows2992 (by decide +kernel)

theorem refl510 : ∀ r ∈ rows510, ∃ q ∈ rows2991, MirrorRow r q :=
  reflectRow_reached rows510 rows2991 (by decide +kernel)

theorem refl511 : ∀ r ∈ rows511, ∃ q ∈ rows2990, MirrorRow r q :=
  reflectRow_reached rows511 rows2990 (by decide +kernel)

theorem refl512 : ∀ r ∈ rows512, ∃ q ∈ rows2989, MirrorRow r q :=
  reflectRow_reached rows512 rows2989 (by decide +kernel)

theorem refl513 : ∀ r ∈ rows513, ∃ q ∈ rows2988, MirrorRow r q :=
  reflectRow_reached rows513 rows2988 (by decide +kernel)

theorem refl514 : ∀ r ∈ rows514, ∃ q ∈ rows2987, MirrorRow r q :=
  reflectRow_reached rows514 rows2987 (by decide +kernel)

theorem refl515 : ∀ r ∈ rows515, ∃ q ∈ rows2986, MirrorRow r q :=
  reflectRow_reached rows515 rows2986 (by decide +kernel)

theorem refl516 : ∀ r ∈ rows516, ∃ q ∈ rows2985, MirrorRow r q :=
  reflectRow_reached rows516 rows2985 (by decide +kernel)

theorem refl517 : ∀ r ∈ rows517, ∃ q ∈ rows2984, MirrorRow r q :=
  reflectRow_reached rows517 rows2984 (by decide +kernel)

theorem refl518 : ∀ r ∈ rows518, ∃ q ∈ rows2983, MirrorRow r q :=
  reflectRow_reached rows518 rows2983 (by decide +kernel)

theorem refl519 : ∀ r ∈ rows519, ∃ q ∈ rows2982, MirrorRow r q :=
  reflectRow_reached rows519 rows2982 (by decide +kernel)

theorem refl520 : ∀ r ∈ rows520, ∃ q ∈ rows2981, MirrorRow r q :=
  reflectRow_reached rows520 rows2981 (by decide +kernel)

theorem refl521 : ∀ r ∈ rows521, ∃ q ∈ rows2980, MirrorRow r q :=
  reflectRow_reached rows521 rows2980 (by decide +kernel)

theorem refl522 : ∀ r ∈ rows522, ∃ q ∈ rows2979, MirrorRow r q :=
  reflectRow_reached rows522 rows2979 (by decide +kernel)

theorem refl523 : ∀ r ∈ rows523, ∃ q ∈ rows2978, MirrorRow r q :=
  reflectRow_reached rows523 rows2978 (by decide +kernel)

theorem refl524 : ∀ r ∈ rows524, ∃ q ∈ rows2977, MirrorRow r q :=
  reflectRow_reached rows524 rows2977 (by decide +kernel)

theorem refl525 : ∀ r ∈ rows525, ∃ q ∈ rows2976, MirrorRow r q :=
  reflectRow_reached rows525 rows2976 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair506 : RangePair 506 507 :=
  onePair 506 (pair_covered ret_all_complete scope ranks506 linked (by decide +kernel) 506 22 (by decide)
    rows506 rows2995 actual506 actual2995 refl506 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check506))

private theorem pair507 : RangePair 507 508 :=
  onePair 507 (pair_covered ret_all_complete scope ranks507 linked (by decide +kernel) 507 22 (by decide)
    rows507 rows2994 actual507 actual2994 refl507 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check507))

private theorem pair508 : RangePair 508 509 :=
  onePair 508 (pair_covered ret_all_complete scope ranks508 linked (by decide +kernel) 508 22 (by decide)
    rows508 rows2993 actual508 actual2993 refl508 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check508))

private theorem pair509 : RangePair 509 510 :=
  onePair 509 (pair_covered ret_all_complete scope ranks509 linked (by decide +kernel) 509 22 (by decide)
    rows509 rows2992 actual509 actual2992 refl509 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check509))

private theorem pair510 : RangePair 510 511 :=
  onePair 510 (pair_covered ret_all_complete scope ranks510 linked (by decide +kernel) 510 22 (by decide)
    rows510 rows2991 actual510 actual2991 refl510 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check510))

private theorem pair511 : RangePair 511 512 :=
  onePair 511 (pair_covered ret_all_complete scope ranks511 linked (by decide +kernel) 511 22 (by decide)
    rows511 rows2990 actual511 actual2990 refl511 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check511))

private theorem pair512 : RangePair 512 513 :=
  onePair 512 (pair_covered ret_all_complete scope ranks512 linked (by decide +kernel) 512 22 (by decide)
    rows512 rows2989 actual512 actual2989 refl512 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check512))

private theorem pair513 : RangePair 513 514 :=
  onePair 513 (pair_covered ret_all_complete scope ranks513 linked (by decide +kernel) 513 22 (by decide)
    rows513 rows2988 actual513 actual2988 refl513 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check513))

private theorem pair514 : RangePair 514 515 :=
  onePair 514 (pair_covered ret_all_complete scope ranks514 linked (by decide +kernel) 514 22 (by decide)
    rows514 rows2987 actual514 actual2987 refl514 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check514))

private theorem pair515 : RangePair 515 516 :=
  onePair 515 (pair_covered ret_all_complete scope ranks515 linked (by decide +kernel) 515 22 (by decide)
    rows515 rows2986 actual515 actual2986 refl515 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check515))

private theorem pair516 : RangePair 516 517 :=
  onePair 516 (pair_covered ret_all_complete scope ranks516 linked (by decide +kernel) 516 22 (by decide)
    rows516 rows2985 actual516 actual2985 refl516 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check516))

private theorem pair517 : RangePair 517 518 :=
  onePair 517 (pair_covered ret_all_complete scope ranks517 linked (by decide +kernel) 517 22 (by decide)
    rows517 rows2984 actual517 actual2984 refl517 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check517))

private theorem pair518 : RangePair 518 519 :=
  onePair 518 (pair_covered ret_all_complete scope ranks518 linked (by decide +kernel) 518 22 (by decide)
    rows518 rows2983 actual518 actual2983 refl518 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check518))

private theorem pair519 : RangePair 519 520 :=
  onePair 519 (pair_covered ret_all_complete scope ranks519 linked (by decide +kernel) 519 22 (by decide)
    rows519 rows2982 actual519 actual2982 refl519 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check519))

private theorem pair520 : RangePair 520 521 :=
  onePair 520 (pair_covered ret_all_complete scope ranks520 linked (by decide +kernel) 520 22 (by decide)
    rows520 rows2981 actual520 actual2981 refl520 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check520))

private theorem pair521 : RangePair 521 522 :=
  onePair 521 (pair_covered ret_all_complete scope ranks521 linked (by decide +kernel) 521 22 (by decide)
    rows521 rows2980 actual521 actual2980 refl521 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check521))

private theorem pair522 : RangePair 522 523 :=
  onePair 522 (pair_covered ret_all_complete scope ranks522 linked (by decide +kernel) 522 22 (by decide)
    rows522 rows2979 actual522 actual2979 refl522 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check522))

private theorem pair523 : RangePair 523 524 :=
  onePair 523 (pair_covered ret_all_complete scope ranks523 linked (by decide +kernel) 523 22 (by decide)
    rows523 rows2978 actual523 actual2978 refl523 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check523))

private theorem pair524 : RangePair 524 525 :=
  onePair 524 (pair_covered ret_all_complete scope ranks524 linked (by decide +kernel) 524 22 (by decide)
    rows524 rows2977 actual524 actual2977 refl524 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check524))

private theorem pair525 : RangePair 525 526 :=
  onePair 525 (pair_covered ret_all_complete scope ranks525 linked (by decide +kernel) 525 22 (by decide)
    rows525 rows2976 actual525 actual2976 refl525 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check525))

theorem complete : RangePair 506 526 := 
  (joinPair (joinPair (joinPair (joinPair pair506 pair507) (joinPair pair508 (joinPair pair509 pair510))) (joinPair (joinPair pair511 pair512) (joinPair pair513 (joinPair pair514 pair515)))) (joinPair (joinPair (joinPair pair516 pair517) (joinPair pair518 (joinPair pair519 pair520))) (joinPair (joinPair pair521 pair522) (joinPair pair523 (joinPair pair524 pair525)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0506_0526
