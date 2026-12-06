import Zimin.F42.BlockCatalogue.UpperBlocks.B0487_0506.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0487_0506
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk9728 {r : LabelGraph.Row} (h : r ∈ r009728) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk9856 {r : LabelGraph.Row} (h : r ∈ r009856) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk9984 {r : LabelGraph.Row} (h : r ∈ r009984) : r ∈ blockRows := by
  have hs : r ∈ seg008192 := by
    simp only [seg008192, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs))))))))))))

private theorem chunk45696 {r : LabelGraph.Row} (h : r ∈ r045696) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk45824 {r : LabelGraph.Row} (h : r ∈ r045824) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk45952 {r : LabelGraph.Row} (h : r ∈ r045952) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src487 : rows487 = (r009728.drop 61).take 17 := by decide +kernel
theorem actual487 (r : LabelGraph.Row) (hr : r ∈ rows487) : r ∈ blockRows := by
  rw [src487] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src488 : rows488 = (r009728.drop 78).take 12 := by decide +kernel
theorem actual488 (r : LabelGraph.Row) (hr : r ∈ rows488) : r ∈ blockRows := by
  rw [src488] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src489 : rows489 = (r009728.drop 90).take 15 := by decide +kernel
theorem actual489 (r : LabelGraph.Row) (hr : r ∈ rows489) : r ∈ blockRows := by
  rw [src489] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src490 : rows490 = (r009728.drop 105).take 15 := by decide +kernel
theorem actual490 (r : LabelGraph.Row) (hr : r ∈ rows490) : r ∈ blockRows := by
  rw [src490] at hr
  exact chunk9728 (mem_slice rfl hr)

private theorem src491 : rows491 = (r009728.drop 120).take 8 ++ (r009856.drop 0).take 7 := by decide +kernel
theorem actual491 (r : LabelGraph.Row) (hr : r ∈ rows491) : r ∈ blockRows := by
  rw [src491] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk9728 (mem_slice rfl h)) (fun h => chunk9856 (mem_slice rfl h))

private theorem src492 : rows492 = (r009856.drop 7).take 15 := by decide +kernel
theorem actual492 (r : LabelGraph.Row) (hr : r ∈ rows492) : r ∈ blockRows := by
  rw [src492] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src493 : rows493 = (r009856.drop 22).take 11 := by decide +kernel
theorem actual493 (r : LabelGraph.Row) (hr : r ∈ rows493) : r ∈ blockRows := by
  rw [src493] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src494 : rows494 = (r009856.drop 33).take 15 := by decide +kernel
theorem actual494 (r : LabelGraph.Row) (hr : r ∈ rows494) : r ∈ blockRows := by
  rw [src494] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src495 : rows495 = (r009856.drop 48).take 15 := by decide +kernel
theorem actual495 (r : LabelGraph.Row) (hr : r ∈ rows495) : r ∈ blockRows := by
  rw [src495] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src496 : rows496 = (r009856.drop 63).take 15 := by decide +kernel
theorem actual496 (r : LabelGraph.Row) (hr : r ∈ rows496) : r ∈ blockRows := by
  rw [src496] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src497 : rows497 = (r009856.drop 78).take 15 := by decide +kernel
theorem actual497 (r : LabelGraph.Row) (hr : r ∈ rows497) : r ∈ blockRows := by
  rw [src497] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src498 : rows498 = (r009856.drop 93).take 17 := by decide +kernel
theorem actual498 (r : LabelGraph.Row) (hr : r ∈ rows498) : r ∈ blockRows := by
  rw [src498] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src499 : rows499 = (r009856.drop 110).take 11 := by decide +kernel
theorem actual499 (r : LabelGraph.Row) (hr : r ∈ rows499) : r ∈ blockRows := by
  rw [src499] at hr
  exact chunk9856 (mem_slice rfl hr)

private theorem src500 : rows500 = (r009856.drop 121).take 7 ++ (r009984.drop 0).take 5 := by decide +kernel
theorem actual500 (r : LabelGraph.Row) (hr : r ∈ rows500) : r ∈ blockRows := by
  rw [src500] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk9856 (mem_slice rfl h)) (fun h => chunk9984 (mem_slice rfl h))

private theorem src501 : rows501 = (r009984.drop 5).take 15 := by decide +kernel
theorem actual501 (r : LabelGraph.Row) (hr : r ∈ rows501) : r ∈ blockRows := by
  rw [src501] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src502 : rows502 = (r009984.drop 20).take 15 := by decide +kernel
theorem actual502 (r : LabelGraph.Row) (hr : r ∈ rows502) : r ∈ blockRows := by
  rw [src502] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src503 : rows503 = (r009984.drop 35).take 15 := by decide +kernel
theorem actual503 (r : LabelGraph.Row) (hr : r ∈ rows503) : r ∈ blockRows := by
  rw [src503] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src504 : rows504 = (r009984.drop 50).take 15 := by decide +kernel
theorem actual504 (r : LabelGraph.Row) (hr : r ∈ rows504) : r ∈ blockRows := by
  rw [src504] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src505 : rows505 = (r009984.drop 65).take 15 := by decide +kernel
theorem actual505 (r : LabelGraph.Row) (hr : r ∈ rows505) : r ∈ blockRows := by
  rw [src505] at hr
  exact chunk9984 (mem_slice rfl hr)

private theorem src2996 : rows2996 = (r045696.drop 54).take 15 := by decide +kernel
theorem actual2996 (r : LabelGraph.Row) (hr : r ∈ rows2996) : r ∈ blockRows := by
  rw [src2996] at hr
  exact chunk45696 (mem_slice rfl hr)

private theorem src2997 : rows2997 = (r045696.drop 69).take 15 := by decide +kernel
theorem actual2997 (r : LabelGraph.Row) (hr : r ∈ rows2997) : r ∈ blockRows := by
  rw [src2997] at hr
  exact chunk45696 (mem_slice rfl hr)

private theorem src2998 : rows2998 = (r045696.drop 84).take 15 := by decide +kernel
theorem actual2998 (r : LabelGraph.Row) (hr : r ∈ rows2998) : r ∈ blockRows := by
  rw [src2998] at hr
  exact chunk45696 (mem_slice rfl hr)

private theorem src2999 : rows2999 = (r045696.drop 99).take 15 := by decide +kernel
theorem actual2999 (r : LabelGraph.Row) (hr : r ∈ rows2999) : r ∈ blockRows := by
  rw [src2999] at hr
  exact chunk45696 (mem_slice rfl hr)

private theorem src3000 : rows3000 = (r045696.drop 114).take 14 ++ (r045824.drop 0).take 1 := by decide +kernel
theorem actual3000 (r : LabelGraph.Row) (hr : r ∈ rows3000) : r ∈ blockRows := by
  rw [src3000] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45696 (mem_slice rfl h)) (fun h => chunk45824 (mem_slice rfl h))

private theorem src3001 : rows3001 = (r045824.drop 1).take 12 := by decide +kernel
theorem actual3001 (r : LabelGraph.Row) (hr : r ∈ rows3001) : r ∈ blockRows := by
  rw [src3001] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3002 : rows3002 = (r045824.drop 13).take 11 := by decide +kernel
theorem actual3002 (r : LabelGraph.Row) (hr : r ∈ rows3002) : r ∈ blockRows := by
  rw [src3002] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3003 : rows3003 = (r045824.drop 24).take 17 := by decide +kernel
theorem actual3003 (r : LabelGraph.Row) (hr : r ∈ rows3003) : r ∈ blockRows := by
  rw [src3003] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3004 : rows3004 = (r045824.drop 41).take 15 := by decide +kernel
theorem actual3004 (r : LabelGraph.Row) (hr : r ∈ rows3004) : r ∈ blockRows := by
  rw [src3004] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3005 : rows3005 = (r045824.drop 56).take 15 := by decide +kernel
theorem actual3005 (r : LabelGraph.Row) (hr : r ∈ rows3005) : r ∈ blockRows := by
  rw [src3005] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3006 : rows3006 = (r045824.drop 71).take 15 := by decide +kernel
theorem actual3006 (r : LabelGraph.Row) (hr : r ∈ rows3006) : r ∈ blockRows := by
  rw [src3006] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3007 : rows3007 = (r045824.drop 86).take 15 := by decide +kernel
theorem actual3007 (r : LabelGraph.Row) (hr : r ∈ rows3007) : r ∈ blockRows := by
  rw [src3007] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3008 : rows3008 = (r045824.drop 101).take 11 := by decide +kernel
theorem actual3008 (r : LabelGraph.Row) (hr : r ∈ rows3008) : r ∈ blockRows := by
  rw [src3008] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3009 : rows3009 = (r045824.drop 112).take 15 := by decide +kernel
theorem actual3009 (r : LabelGraph.Row) (hr : r ∈ rows3009) : r ∈ blockRows := by
  rw [src3009] at hr
  exact chunk45824 (mem_slice rfl hr)

private theorem src3010 : rows3010 = (r045824.drop 127).take 1 ++ (r045952.drop 0).take 14 := by decide +kernel
theorem actual3010 (r : LabelGraph.Row) (hr : r ∈ rows3010) : r ∈ blockRows := by
  rw [src3010] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk45824 (mem_slice rfl h)) (fun h => chunk45952 (mem_slice rfl h))

private theorem src3011 : rows3011 = (r045952.drop 14).take 15 := by decide +kernel
theorem actual3011 (r : LabelGraph.Row) (hr : r ∈ rows3011) : r ∈ blockRows := by
  rw [src3011] at hr
  exact chunk45952 (mem_slice rfl hr)

private theorem src3012 : rows3012 = (r045952.drop 29).take 15 := by decide +kernel
theorem actual3012 (r : LabelGraph.Row) (hr : r ∈ rows3012) : r ∈ blockRows := by
  rw [src3012] at hr
  exact chunk45952 (mem_slice rfl hr)

private theorem src3013 : rows3013 = (r045952.drop 44).take 12 := by decide +kernel
theorem actual3013 (r : LabelGraph.Row) (hr : r ∈ rows3013) : r ∈ blockRows := by
  rw [src3013] at hr
  exact chunk45952 (mem_slice rfl hr)

private theorem src3014 : rows3014 = (r045952.drop 56).take 17 := by decide +kernel
theorem actual3014 (r : LabelGraph.Row) (hr : r ∈ rows3014) : r ∈ blockRows := by
  rw [src3014] at hr
  exact chunk45952 (mem_slice rfl hr)

theorem refl487 : ∀ r ∈ rows487, ∃ q ∈ rows3014, MirrorRow r q :=
  reflectRow_reached rows487 rows3014 (by decide +kernel)

theorem refl488 : ∀ r ∈ rows488, ∃ q ∈ rows3013, MirrorRow r q :=
  reflectRow_reached rows488 rows3013 (by decide +kernel)

theorem refl489 : ∀ r ∈ rows489, ∃ q ∈ rows3012, MirrorRow r q :=
  reflectRow_reached rows489 rows3012 (by decide +kernel)

theorem refl490 : ∀ r ∈ rows490, ∃ q ∈ rows3011, MirrorRow r q :=
  reflectRow_reached rows490 rows3011 (by decide +kernel)

theorem refl491 : ∀ r ∈ rows491, ∃ q ∈ rows3010, MirrorRow r q :=
  reflectRow_reached rows491 rows3010 (by decide +kernel)

theorem refl492 : ∀ r ∈ rows492, ∃ q ∈ rows3009, MirrorRow r q :=
  reflectRow_reached rows492 rows3009 (by decide +kernel)

theorem refl493 : ∀ r ∈ rows493, ∃ q ∈ rows3008, MirrorRow r q :=
  reflectRow_reached rows493 rows3008 (by decide +kernel)

theorem refl494 : ∀ r ∈ rows494, ∃ q ∈ rows3007, MirrorRow r q :=
  reflectRow_reached rows494 rows3007 (by decide +kernel)

theorem refl495 : ∀ r ∈ rows495, ∃ q ∈ rows3006, MirrorRow r q :=
  reflectRow_reached rows495 rows3006 (by decide +kernel)

theorem refl496 : ∀ r ∈ rows496, ∃ q ∈ rows3005, MirrorRow r q :=
  reflectRow_reached rows496 rows3005 (by decide +kernel)

theorem refl497 : ∀ r ∈ rows497, ∃ q ∈ rows3004, MirrorRow r q :=
  reflectRow_reached rows497 rows3004 (by decide +kernel)

theorem refl498 : ∀ r ∈ rows498, ∃ q ∈ rows3003, MirrorRow r q :=
  reflectRow_reached rows498 rows3003 (by decide +kernel)

theorem refl499 : ∀ r ∈ rows499, ∃ q ∈ rows3002, MirrorRow r q :=
  reflectRow_reached rows499 rows3002 (by decide +kernel)

theorem refl500 : ∀ r ∈ rows500, ∃ q ∈ rows3001, MirrorRow r q :=
  reflectRow_reached rows500 rows3001 (by decide +kernel)

theorem refl501 : ∀ r ∈ rows501, ∃ q ∈ rows3000, MirrorRow r q :=
  reflectRow_reached rows501 rows3000 (by decide +kernel)

theorem refl502 : ∀ r ∈ rows502, ∃ q ∈ rows2999, MirrorRow r q :=
  reflectRow_reached rows502 rows2999 (by decide +kernel)

theorem refl503 : ∀ r ∈ rows503, ∃ q ∈ rows2998, MirrorRow r q :=
  reflectRow_reached rows503 rows2998 (by decide +kernel)

theorem refl504 : ∀ r ∈ rows504, ∃ q ∈ rows2997, MirrorRow r q :=
  reflectRow_reached rows504 rows2997 (by decide +kernel)

theorem refl505 : ∀ r ∈ rows505, ∃ q ∈ rows2996, MirrorRow r q :=
  reflectRow_reached rows505 rows2996 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair487 : RangePair 487 488 :=
  onePair 487 (pair_covered ret_all_complete scope ranks487 linked (by decide +kernel) 487 22 (by decide)
    rows487 rows3014 actual487 actual3014 refl487 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check487))

private theorem pair488 : RangePair 488 489 :=
  onePair 488 (pair_covered ret_all_complete scope ranks488 linked (by decide +kernel) 488 22 (by decide)
    rows488 rows3013 actual488 actual3013 refl488 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check488))

private theorem pair489 : RangePair 489 490 :=
  onePair 489 (pair_covered ret_all_complete scope ranks489 linked (by decide +kernel) 489 22 (by decide)
    rows489 rows3012 actual489 actual3012 refl489 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check489))

private theorem pair490 : RangePair 490 491 :=
  onePair 490 (pair_covered ret_all_complete scope ranks490 linked (by decide +kernel) 490 22 (by decide)
    rows490 rows3011 actual490 actual3011 refl490 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check490))

private theorem pair491 : RangePair 491 492 :=
  onePair 491 (pair_covered ret_all_complete scope ranks491 linked (by decide +kernel) 491 22 (by decide)
    rows491 rows3010 actual491 actual3010 refl491 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check491))

private theorem pair492 : RangePair 492 493 :=
  onePair 492 (pair_covered ret_all_complete scope ranks492 linked (by decide +kernel) 492 22 (by decide)
    rows492 rows3009 actual492 actual3009 refl492 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check492))

private theorem pair493 : RangePair 493 494 :=
  onePair 493 (pair_covered ret_all_complete scope ranks493 linked (by decide +kernel) 493 22 (by decide)
    rows493 rows3008 actual493 actual3008 refl493 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check493))

private theorem pair494 : RangePair 494 495 :=
  onePair 494 (pair_covered ret_all_complete scope ranks494 linked (by decide +kernel) 494 22 (by decide)
    rows494 rows3007 actual494 actual3007 refl494 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check494))

private theorem pair495 : RangePair 495 496 :=
  onePair 495 (pair_covered ret_all_complete scope ranks495 linked (by decide +kernel) 495 22 (by decide)
    rows495 rows3006 actual495 actual3006 refl495 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check495))

private theorem pair496 : RangePair 496 497 :=
  onePair 496 (pair_covered ret_all_complete scope ranks496 linked (by decide +kernel) 496 22 (by decide)
    rows496 rows3005 actual496 actual3005 refl496 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check496))

private theorem pair497 : RangePair 497 498 :=
  onePair 497 (pair_covered ret_all_complete scope ranks497 linked (by decide +kernel) 497 22 (by decide)
    rows497 rows3004 actual497 actual3004 refl497 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check497))

private theorem pair498 : RangePair 498 499 :=
  onePair 498 (pair_covered ret_all_complete scope ranks498 linked (by decide +kernel) 498 22 (by decide)
    rows498 rows3003 actual498 actual3003 refl498 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check498))

private theorem pair499 : RangePair 499 500 :=
  onePair 499 (pair_covered ret_all_complete scope ranks499 linked (by decide +kernel) 499 22 (by decide)
    rows499 rows3002 actual499 actual3002 refl499 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check499))

private theorem pair500 : RangePair 500 501 :=
  onePair 500 (pair_covered ret_all_complete scope ranks500 linked (by decide +kernel) 500 22 (by decide)
    rows500 rows3001 actual500 actual3001 refl500 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check500))

private theorem pair501 : RangePair 501 502 :=
  onePair 501 (pair_covered ret_all_complete scope ranks501 linked (by decide +kernel) 501 22 (by decide)
    rows501 rows3000 actual501 actual3000 refl501 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check501))

private theorem pair502 : RangePair 502 503 :=
  onePair 502 (pair_covered ret_all_complete scope ranks502 linked (by decide +kernel) 502 22 (by decide)
    rows502 rows2999 actual502 actual2999 refl502 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check502))

private theorem pair503 : RangePair 503 504 :=
  onePair 503 (pair_covered ret_all_complete scope ranks503 linked (by decide +kernel) 503 22 (by decide)
    rows503 rows2998 actual503 actual2998 refl503 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check503))

private theorem pair504 : RangePair 504 505 :=
  onePair 504 (pair_covered ret_all_complete scope ranks504 linked (by decide +kernel) 504 22 (by decide)
    rows504 rows2997 actual504 actual2997 refl504 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check504))

private theorem pair505 : RangePair 505 506 :=
  onePair 505 (pair_covered ret_all_complete scope ranks505 linked (by decide +kernel) 505 22 (by decide)
    rows505 rows2996 actual505 actual2996 refl505 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check505))

theorem complete : RangePair 487 506 := 
  (joinPair (joinPair (joinPair (joinPair pair487 pair488) (joinPair pair489 pair490)) (joinPair (joinPair pair491 pair492) (joinPair pair493 (joinPair pair494 pair495)))) (joinPair (joinPair (joinPair pair496 pair497) (joinPair pair498 (joinPair pair499 pair500))) (joinPair (joinPair pair501 pair502) (joinPair pair503 (joinPair pair504 pair505)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0487_0506
