import Zimin.F42.BlockCatalogue.UpperBlocks.B0052_0065.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0052_0065
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk1024 {r : LabelGraph.Row} (h : r ∈ r001024) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1152 {r : LabelGraph.Row} (h : r ∈ r001152) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk1280 {r : LabelGraph.Row} (h : r ∈ r001280) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk54400 {r : LabelGraph.Row} (h : r ∈ r054400) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54528 {r : LabelGraph.Row} (h : r ∈ r054528) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem chunk54656 {r : LabelGraph.Row} (h : r ∈ r054656) : r ∈ blockRows := by
  have hs : r ∈ seg053248 := by
    simp only [seg053248, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inr (hs)

private theorem src52 : rows52 = (r001024.drop 36).take 25 := by decide +kernel
theorem actual52 (r : LabelGraph.Row) (hr : r ∈ rows52) : r ∈ blockRows := by
  rw [src52] at hr
  exact chunk1024 (mem_slice rfl hr)

private theorem src53 : rows53 = (r001024.drop 61).take 25 := by decide +kernel
theorem actual53 (r : LabelGraph.Row) (hr : r ∈ rows53) : r ∈ blockRows := by
  rw [src53] at hr
  exact chunk1024 (mem_slice rfl hr)

private theorem src54 : rows54 = (r001024.drop 86).take 17 := by decide +kernel
theorem actual54 (r : LabelGraph.Row) (hr : r ∈ rows54) : r ∈ blockRows := by
  rw [src54] at hr
  exact chunk1024 (mem_slice rfl hr)

private theorem src55 : rows55 = (r001024.drop 103).take 25 := by decide +kernel
theorem actual55 (r : LabelGraph.Row) (hr : r ∈ rows55) : r ∈ blockRows := by
  rw [src55] at hr
  exact chunk1024 (mem_slice rfl hr)

private theorem src56 : rows56 = (r001152.drop 0).take 25 := by decide +kernel
theorem actual56 (r : LabelGraph.Row) (hr : r ∈ rows56) : r ∈ blockRows := by
  rw [src56] at hr
  exact chunk1152 (mem_slice rfl hr)

private theorem src57 : rows57 = (r001152.drop 25).take 17 := by decide +kernel
theorem actual57 (r : LabelGraph.Row) (hr : r ∈ rows57) : r ∈ blockRows := by
  rw [src57] at hr
  exact chunk1152 (mem_slice rfl hr)

private theorem src58 : rows58 = (r001152.drop 42).take 25 := by decide +kernel
theorem actual58 (r : LabelGraph.Row) (hr : r ∈ rows58) : r ∈ blockRows := by
  rw [src58] at hr
  exact chunk1152 (mem_slice rfl hr)

private theorem src59 : rows59 = (r001152.drop 67).take 25 := by decide +kernel
theorem actual59 (r : LabelGraph.Row) (hr : r ∈ rows59) : r ∈ blockRows := by
  rw [src59] at hr
  exact chunk1152 (mem_slice rfl hr)

private theorem src60 : rows60 = (r001152.drop 92).take 17 := by decide +kernel
theorem actual60 (r : LabelGraph.Row) (hr : r ∈ rows60) : r ∈ blockRows := by
  rw [src60] at hr
  exact chunk1152 (mem_slice rfl hr)

private theorem src61 : rows61 = (r001152.drop 109).take 19 ++ (r001280.drop 0).take 6 := by decide +kernel
theorem actual61 (r : LabelGraph.Row) (hr : r ∈ rows61) : r ∈ blockRows := by
  rw [src61] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk1152 (mem_slice rfl h)) (fun h => chunk1280 (mem_slice rfl h))

private theorem src62 : rows62 = (r001280.drop 6).take 25 := by decide +kernel
theorem actual62 (r : LabelGraph.Row) (hr : r ∈ rows62) : r ∈ blockRows := by
  rw [src62] at hr
  exact chunk1280 (mem_slice rfl hr)

private theorem src63 : rows63 = (r001280.drop 31).take 17 := by decide +kernel
theorem actual63 (r : LabelGraph.Row) (hr : r ∈ rows63) : r ∈ blockRows := by
  rw [src63] at hr
  exact chunk1280 (mem_slice rfl hr)

private theorem src64 : rows64 = (r001280.drop 48).take 25 := by decide +kernel
theorem actual64 (r : LabelGraph.Row) (hr : r ∈ rows64) : r ∈ blockRows := by
  rw [src64] at hr
  exact chunk1280 (mem_slice rfl hr)

private theorem src3437 : rows3437 = (r054400.drop 61).take 25 := by decide +kernel
theorem actual3437 (r : LabelGraph.Row) (hr : r ∈ rows3437) : r ∈ blockRows := by
  rw [src3437] at hr
  exact chunk54400 (mem_slice rfl hr)

private theorem src3438 : rows3438 = (r054400.drop 86).take 17 := by decide +kernel
theorem actual3438 (r : LabelGraph.Row) (hr : r ∈ rows3438) : r ∈ blockRows := by
  rw [src3438] at hr
  exact chunk54400 (mem_slice rfl hr)

private theorem src3439 : rows3439 = (r054400.drop 103).take 25 := by decide +kernel
theorem actual3439 (r : LabelGraph.Row) (hr : r ∈ rows3439) : r ∈ blockRows := by
  rw [src3439] at hr
  exact chunk54400 (mem_slice rfl hr)

private theorem src3440 : rows3440 = (r054528.drop 0).take 25 := by decide +kernel
theorem actual3440 (r : LabelGraph.Row) (hr : r ∈ rows3440) : r ∈ blockRows := by
  rw [src3440] at hr
  exact chunk54528 (mem_slice rfl hr)

private theorem src3441 : rows3441 = (r054528.drop 25).take 17 := by decide +kernel
theorem actual3441 (r : LabelGraph.Row) (hr : r ∈ rows3441) : r ∈ blockRows := by
  rw [src3441] at hr
  exact chunk54528 (mem_slice rfl hr)

private theorem src3442 : rows3442 = (r054528.drop 42).take 25 := by decide +kernel
theorem actual3442 (r : LabelGraph.Row) (hr : r ∈ rows3442) : r ∈ blockRows := by
  rw [src3442] at hr
  exact chunk54528 (mem_slice rfl hr)

private theorem src3443 : rows3443 = (r054528.drop 67).take 25 := by decide +kernel
theorem actual3443 (r : LabelGraph.Row) (hr : r ∈ rows3443) : r ∈ blockRows := by
  rw [src3443] at hr
  exact chunk54528 (mem_slice rfl hr)

private theorem src3444 : rows3444 = (r054528.drop 92).take 17 := by decide +kernel
theorem actual3444 (r : LabelGraph.Row) (hr : r ∈ rows3444) : r ∈ blockRows := by
  rw [src3444] at hr
  exact chunk54528 (mem_slice rfl hr)

private theorem src3445 : rows3445 = (r054528.drop 109).take 19 ++ (r054656.drop 0).take 6 := by decide +kernel
theorem actual3445 (r : LabelGraph.Row) (hr : r ∈ rows3445) : r ∈ blockRows := by
  rw [src3445] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk54528 (mem_slice rfl h)) (fun h => chunk54656 (mem_slice rfl h))

private theorem src3446 : rows3446 = (r054656.drop 6).take 25 := by decide +kernel
theorem actual3446 (r : LabelGraph.Row) (hr : r ∈ rows3446) : r ∈ blockRows := by
  rw [src3446] at hr
  exact chunk54656 (mem_slice rfl hr)

private theorem src3447 : rows3447 = (r054656.drop 31).take 17 := by decide +kernel
theorem actual3447 (r : LabelGraph.Row) (hr : r ∈ rows3447) : r ∈ blockRows := by
  rw [src3447] at hr
  exact chunk54656 (mem_slice rfl hr)

private theorem src3448 : rows3448 = (r054656.drop 48).take 25 := by decide +kernel
theorem actual3448 (r : LabelGraph.Row) (hr : r ∈ rows3448) : r ∈ blockRows := by
  rw [src3448] at hr
  exact chunk54656 (mem_slice rfl hr)

private theorem src3449 : rows3449 = (r054656.drop 73).take 25 := by decide +kernel
theorem actual3449 (r : LabelGraph.Row) (hr : r ∈ rows3449) : r ∈ blockRows := by
  rw [src3449] at hr
  exact chunk54656 (mem_slice rfl hr)

theorem refl52 : ∀ r ∈ rows52, ∃ q ∈ rows3449, MirrorRow r q :=
  reflectRow_reached rows52 rows3449 (by decide +kernel)

theorem refl53 : ∀ r ∈ rows53, ∃ q ∈ rows3448, MirrorRow r q :=
  reflectRow_reached rows53 rows3448 (by decide +kernel)

theorem refl54 : ∀ r ∈ rows54, ∃ q ∈ rows3447, MirrorRow r q :=
  reflectRow_reached rows54 rows3447 (by decide +kernel)

theorem refl55 : ∀ r ∈ rows55, ∃ q ∈ rows3446, MirrorRow r q :=
  reflectRow_reached rows55 rows3446 (by decide +kernel)

theorem refl56 : ∀ r ∈ rows56, ∃ q ∈ rows3445, MirrorRow r q :=
  reflectRow_reached rows56 rows3445 (by decide +kernel)

theorem refl57 : ∀ r ∈ rows57, ∃ q ∈ rows3444, MirrorRow r q :=
  reflectRow_reached rows57 rows3444 (by decide +kernel)

theorem refl58 : ∀ r ∈ rows58, ∃ q ∈ rows3443, MirrorRow r q :=
  reflectRow_reached rows58 rows3443 (by decide +kernel)

theorem refl59 : ∀ r ∈ rows59, ∃ q ∈ rows3442, MirrorRow r q :=
  reflectRow_reached rows59 rows3442 (by decide +kernel)

theorem refl60 : ∀ r ∈ rows60, ∃ q ∈ rows3441, MirrorRow r q :=
  reflectRow_reached rows60 rows3441 (by decide +kernel)

theorem refl61 : ∀ r ∈ rows61, ∃ q ∈ rows3440, MirrorRow r q :=
  reflectRow_reached rows61 rows3440 (by decide +kernel)

theorem refl62 : ∀ r ∈ rows62, ∃ q ∈ rows3439, MirrorRow r q :=
  reflectRow_reached rows62 rows3439 (by decide +kernel)

theorem refl63 : ∀ r ∈ rows63, ∃ q ∈ rows3438, MirrorRow r q :=
  reflectRow_reached rows63 rows3438 (by decide +kernel)

theorem refl64 : ∀ r ∈ rows64, ∃ q ∈ rows3437, MirrorRow r q :=
  reflectRow_reached rows64 rows3437 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair52 : RangePair 52 53 :=
  onePair 52 (pair_covered ret_all_complete scope ranks52 linked (by decide +kernel) 52 22 (by decide)
    rows52 rows3449 actual52 actual3449 refl52 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check52))

private theorem pair53 : RangePair 53 54 :=
  onePair 53 (pair_covered ret_all_complete scope ranks53 linked (by decide +kernel) 53 22 (by decide)
    rows53 rows3448 actual53 actual3448 refl53 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check53))

private theorem pair54 : RangePair 54 55 :=
  onePair 54 (pair_covered ret_all_complete scope ranks54 linked (by decide +kernel) 54 22 (by decide)
    rows54 rows3447 actual54 actual3447 refl54 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check54))

private theorem pair55 : RangePair 55 56 :=
  onePair 55 (pair_covered ret_all_complete scope ranks55 linked (by decide +kernel) 55 22 (by decide)
    rows55 rows3446 actual55 actual3446 refl55 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check55))

private theorem pair56 : RangePair 56 57 :=
  onePair 56 (pair_covered ret_all_complete scope ranks56 linked (by decide +kernel) 56 22 (by decide)
    rows56 rows3445 actual56 actual3445 refl56 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check56))

private theorem pair57 : RangePair 57 58 :=
  onePair 57 (pair_covered ret_all_complete scope ranks57 linked (by decide +kernel) 57 22 (by decide)
    rows57 rows3444 actual57 actual3444 refl57 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check57))

private theorem pair58 : RangePair 58 59 :=
  onePair 58 (pair_covered ret_all_complete scope ranks58 linked (by decide +kernel) 58 22 (by decide)
    rows58 rows3443 actual58 actual3443 refl58 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check58))

private theorem pair59 : RangePair 59 60 :=
  onePair 59 (pair_covered ret_all_complete scope ranks59 linked (by decide +kernel) 59 22 (by decide)
    rows59 rows3442 actual59 actual3442 refl59 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check59))

private theorem pair60 : RangePair 60 61 :=
  onePair 60 (pair_covered ret_all_complete scope ranks60 linked (by decide +kernel) 60 22 (by decide)
    rows60 rows3441 actual60 actual3441 refl60 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check60))

private theorem pair61 : RangePair 61 62 :=
  onePair 61 (pair_covered ret_all_complete scope ranks61 linked (by decide +kernel) 61 22 (by decide)
    rows61 rows3440 actual61 actual3440 refl61 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check61))

private theorem pair62 : RangePair 62 63 :=
  onePair 62 (pair_covered ret_all_complete scope ranks62 linked (by decide +kernel) 62 22 (by decide)
    rows62 rows3439 actual62 actual3439 refl62 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check62))

private theorem pair63 : RangePair 63 64 :=
  onePair 63 (pair_covered ret_all_complete scope ranks63 linked (by decide +kernel) 63 22 (by decide)
    rows63 rows3438 actual63 actual3438 refl63 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check63))

private theorem pair64 : RangePair 64 65 :=
  onePair 64 (pair_covered ret_all_complete scope ranks64 linked (by decide +kernel) 64 22 (by decide)
    rows64 rows3437 actual64 actual3437 refl64 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check64))

theorem complete : RangePair 52 65 := 
  (joinPair (joinPair (joinPair pair52 (joinPair pair53 pair54)) (joinPair pair55 (joinPair pair56 pair57))) (joinPair (joinPair pair58 (joinPair pair59 pair60)) (joinPair (joinPair pair61 pair62) (joinPair pair63 pair64))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0052_0065
