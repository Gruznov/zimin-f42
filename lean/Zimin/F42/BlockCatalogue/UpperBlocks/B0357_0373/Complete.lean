import Zimin.F42.BlockCatalogue.UpperBlocks.B0357_0373.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0357_0373
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk7424 {r : LabelGraph.Row} (h : r ∈ r007424) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7552 {r : LabelGraph.Row} (h : r ∈ r007552) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7680 {r : LabelGraph.Row} (h : r ∈ r007680) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk7808 {r : LabelGraph.Row} (h : r ∈ r007808) : r ∈ blockRows := by
  have hs : r ∈ seg004096 := by
    simp only [seg004096, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hs)))))))))))))

private theorem chunk47872 {r : LabelGraph.Row} (h : r ∈ r047872) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48000 {r : LabelGraph.Row} (h : r ∈ r048000) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48128 {r : LabelGraph.Row} (h : r ∈ r048128) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem chunk48256 {r : LabelGraph.Row} (h : r ∈ r048256) : r ∈ blockRows := by
  have hs : r ∈ seg045056 := by
    simp only [seg045056, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inr (hs)))

private theorem src357 : rows357 = (r007424.drop 77).take 25 := by decide +kernel
theorem actual357 (r : LabelGraph.Row) (hr : r ∈ rows357) : r ∈ blockRows := by
  rw [src357] at hr
  exact chunk7424 (mem_slice rfl hr)

private theorem src358 : rows358 = (r007424.drop 102).take 25 := by decide +kernel
theorem actual358 (r : LabelGraph.Row) (hr : r ∈ rows358) : r ∈ blockRows := by
  rw [src358] at hr
  exact chunk7424 (mem_slice rfl hr)

private theorem src359 : rows359 = (r007424.drop 127).take 1 ++ (r007552.drop 0).take 24 := by decide +kernel
theorem actual359 (r : LabelGraph.Row) (hr : r ∈ rows359) : r ∈ blockRows := by
  rw [src359] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk7424 (mem_slice rfl h)) (fun h => chunk7552 (mem_slice rfl h))

private theorem src360 : rows360 = (r007552.drop 24).take 17 := by decide +kernel
theorem actual360 (r : LabelGraph.Row) (hr : r ∈ rows360) : r ∈ blockRows := by
  rw [src360] at hr
  exact chunk7552 (mem_slice rfl hr)

private theorem src361 : rows361 = (r007552.drop 41).take 25 := by decide +kernel
theorem actual361 (r : LabelGraph.Row) (hr : r ∈ rows361) : r ∈ blockRows := by
  rw [src361] at hr
  exact chunk7552 (mem_slice rfl hr)

private theorem src362 : rows362 = (r007552.drop 66).take 17 := by decide +kernel
theorem actual362 (r : LabelGraph.Row) (hr : r ∈ rows362) : r ∈ blockRows := by
  rw [src362] at hr
  exact chunk7552 (mem_slice rfl hr)

private theorem src363 : rows363 = (r007552.drop 83).take 17 := by decide +kernel
theorem actual363 (r : LabelGraph.Row) (hr : r ∈ rows363) : r ∈ blockRows := by
  rw [src363] at hr
  exact chunk7552 (mem_slice rfl hr)

private theorem src364 : rows364 = (r007552.drop 100).take 25 := by decide +kernel
theorem actual364 (r : LabelGraph.Row) (hr : r ∈ rows364) : r ∈ blockRows := by
  rw [src364] at hr
  exact chunk7552 (mem_slice rfl hr)

private theorem src365 : rows365 = (r007552.drop 125).take 3 ++ (r007680.drop 0).take 22 := by decide +kernel
theorem actual365 (r : LabelGraph.Row) (hr : r ∈ rows365) : r ∈ blockRows := by
  rw [src365] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk7552 (mem_slice rfl h)) (fun h => chunk7680 (mem_slice rfl h))

private theorem src366 : rows366 = (r007680.drop 22).take 25 := by decide +kernel
theorem actual366 (r : LabelGraph.Row) (hr : r ∈ rows366) : r ∈ blockRows := by
  rw [src366] at hr
  exact chunk7680 (mem_slice rfl hr)

private theorem src367 : rows367 = (r007680.drop 47).take 17 := by decide +kernel
theorem actual367 (r : LabelGraph.Row) (hr : r ∈ rows367) : r ∈ blockRows := by
  rw [src367] at hr
  exact chunk7680 (mem_slice rfl hr)

private theorem src368 : rows368 = (r007680.drop 64).take 25 := by decide +kernel
theorem actual368 (r : LabelGraph.Row) (hr : r ∈ rows368) : r ∈ blockRows := by
  rw [src368] at hr
  exact chunk7680 (mem_slice rfl hr)

private theorem src369 : rows369 = (r007680.drop 89).take 25 := by decide +kernel
theorem actual369 (r : LabelGraph.Row) (hr : r ∈ rows369) : r ∈ blockRows := by
  rw [src369] at hr
  exact chunk7680 (mem_slice rfl hr)

private theorem src370 : rows370 = (r007680.drop 114).take 14 ++ (r007808.drop 0).take 3 := by decide +kernel
theorem actual370 (r : LabelGraph.Row) (hr : r ∈ rows370) : r ∈ blockRows := by
  rw [src370] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk7680 (mem_slice rfl h)) (fun h => chunk7808 (mem_slice rfl h))

private theorem src371 : rows371 = (r007808.drop 3).take 17 := by decide +kernel
theorem actual371 (r : LabelGraph.Row) (hr : r ∈ rows371) : r ∈ blockRows := by
  rw [src371] at hr
  exact chunk7808 (mem_slice rfl hr)

private theorem src372 : rows372 = (r007808.drop 20).take 17 := by decide +kernel
theorem actual372 (r : LabelGraph.Row) (hr : r ∈ rows372) : r ∈ blockRows := by
  rw [src372] at hr
  exact chunk7808 (mem_slice rfl hr)

private theorem src3129 : rows3129 = (r047872.drop 97).take 17 := by decide +kernel
theorem actual3129 (r : LabelGraph.Row) (hr : r ∈ rows3129) : r ∈ blockRows := by
  rw [src3129] at hr
  exact chunk47872 (mem_slice rfl hr)

private theorem src3130 : rows3130 = (r047872.drop 114).take 14 ++ (r048000.drop 0).take 3 := by decide +kernel
theorem actual3130 (r : LabelGraph.Row) (hr : r ∈ rows3130) : r ∈ blockRows := by
  rw [src3130] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk47872 (mem_slice rfl h)) (fun h => chunk48000 (mem_slice rfl h))

private theorem src3131 : rows3131 = (r048000.drop 3).take 17 := by decide +kernel
theorem actual3131 (r : LabelGraph.Row) (hr : r ∈ rows3131) : r ∈ blockRows := by
  rw [src3131] at hr
  exact chunk48000 (mem_slice rfl hr)

private theorem src3132 : rows3132 = (r048000.drop 20).take 25 := by decide +kernel
theorem actual3132 (r : LabelGraph.Row) (hr : r ∈ rows3132) : r ∈ blockRows := by
  rw [src3132] at hr
  exact chunk48000 (mem_slice rfl hr)

private theorem src3133 : rows3133 = (r048000.drop 45).take 25 := by decide +kernel
theorem actual3133 (r : LabelGraph.Row) (hr : r ∈ rows3133) : r ∈ blockRows := by
  rw [src3133] at hr
  exact chunk48000 (mem_slice rfl hr)

private theorem src3134 : rows3134 = (r048000.drop 70).take 17 := by decide +kernel
theorem actual3134 (r : LabelGraph.Row) (hr : r ∈ rows3134) : r ∈ blockRows := by
  rw [src3134] at hr
  exact chunk48000 (mem_slice rfl hr)

private theorem src3135 : rows3135 = (r048000.drop 87).take 25 := by decide +kernel
theorem actual3135 (r : LabelGraph.Row) (hr : r ∈ rows3135) : r ∈ blockRows := by
  rw [src3135] at hr
  exact chunk48000 (mem_slice rfl hr)

private theorem src3136 : rows3136 = (r048000.drop 112).take 16 ++ (r048128.drop 0).take 9 := by decide +kernel
theorem actual3136 (r : LabelGraph.Row) (hr : r ∈ rows3136) : r ∈ blockRows := by
  rw [src3136] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk48000 (mem_slice rfl h)) (fun h => chunk48128 (mem_slice rfl h))

private theorem src3137 : rows3137 = (r048128.drop 9).take 25 := by decide +kernel
theorem actual3137 (r : LabelGraph.Row) (hr : r ∈ rows3137) : r ∈ blockRows := by
  rw [src3137] at hr
  exact chunk48128 (mem_slice rfl hr)

private theorem src3138 : rows3138 = (r048128.drop 34).take 17 := by decide +kernel
theorem actual3138 (r : LabelGraph.Row) (hr : r ∈ rows3138) : r ∈ blockRows := by
  rw [src3138] at hr
  exact chunk48128 (mem_slice rfl hr)

private theorem src3139 : rows3139 = (r048128.drop 51).take 17 := by decide +kernel
theorem actual3139 (r : LabelGraph.Row) (hr : r ∈ rows3139) : r ∈ blockRows := by
  rw [src3139] at hr
  exact chunk48128 (mem_slice rfl hr)

private theorem src3140 : rows3140 = (r048128.drop 68).take 25 := by decide +kernel
theorem actual3140 (r : LabelGraph.Row) (hr : r ∈ rows3140) : r ∈ blockRows := by
  rw [src3140] at hr
  exact chunk48128 (mem_slice rfl hr)

private theorem src3141 : rows3141 = (r048128.drop 93).take 17 := by decide +kernel
theorem actual3141 (r : LabelGraph.Row) (hr : r ∈ rows3141) : r ∈ blockRows := by
  rw [src3141] at hr
  exact chunk48128 (mem_slice rfl hr)

private theorem src3142 : rows3142 = (r048128.drop 110).take 18 ++ (r048256.drop 0).take 7 := by decide +kernel
theorem actual3142 (r : LabelGraph.Row) (hr : r ∈ rows3142) : r ∈ blockRows := by
  rw [src3142] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk48128 (mem_slice rfl h)) (fun h => chunk48256 (mem_slice rfl h))

private theorem src3143 : rows3143 = (r048256.drop 7).take 25 := by decide +kernel
theorem actual3143 (r : LabelGraph.Row) (hr : r ∈ rows3143) : r ∈ blockRows := by
  rw [src3143] at hr
  exact chunk48256 (mem_slice rfl hr)

private theorem src3144 : rows3144 = (r048256.drop 32).take 25 := by decide +kernel
theorem actual3144 (r : LabelGraph.Row) (hr : r ∈ rows3144) : r ∈ blockRows := by
  rw [src3144] at hr
  exact chunk48256 (mem_slice rfl hr)

theorem refl357 : ∀ r ∈ rows357, ∃ q ∈ rows3144, MirrorRow r q :=
  reflectRow_reached rows357 rows3144 (by decide +kernel)

theorem refl358 : ∀ r ∈ rows358, ∃ q ∈ rows3143, MirrorRow r q :=
  reflectRow_reached rows358 rows3143 (by decide +kernel)

theorem refl359 : ∀ r ∈ rows359, ∃ q ∈ rows3142, MirrorRow r q :=
  reflectRow_reached rows359 rows3142 (by decide +kernel)

theorem refl360 : ∀ r ∈ rows360, ∃ q ∈ rows3141, MirrorRow r q :=
  reflectRow_reached rows360 rows3141 (by decide +kernel)

theorem refl361 : ∀ r ∈ rows361, ∃ q ∈ rows3140, MirrorRow r q :=
  reflectRow_reached rows361 rows3140 (by decide +kernel)

theorem refl362 : ∀ r ∈ rows362, ∃ q ∈ rows3139, MirrorRow r q :=
  reflectRow_reached rows362 rows3139 (by decide +kernel)

theorem refl363 : ∀ r ∈ rows363, ∃ q ∈ rows3138, MirrorRow r q :=
  reflectRow_reached rows363 rows3138 (by decide +kernel)

theorem refl364 : ∀ r ∈ rows364, ∃ q ∈ rows3137, MirrorRow r q :=
  reflectRow_reached rows364 rows3137 (by decide +kernel)

theorem refl365 : ∀ r ∈ rows365, ∃ q ∈ rows3136, MirrorRow r q :=
  reflectRow_reached rows365 rows3136 (by decide +kernel)

theorem refl366 : ∀ r ∈ rows366, ∃ q ∈ rows3135, MirrorRow r q :=
  reflectRow_reached rows366 rows3135 (by decide +kernel)

theorem refl367 : ∀ r ∈ rows367, ∃ q ∈ rows3134, MirrorRow r q :=
  reflectRow_reached rows367 rows3134 (by decide +kernel)

theorem refl368 : ∀ r ∈ rows368, ∃ q ∈ rows3133, MirrorRow r q :=
  reflectRow_reached rows368 rows3133 (by decide +kernel)

theorem refl369 : ∀ r ∈ rows369, ∃ q ∈ rows3132, MirrorRow r q :=
  reflectRow_reached rows369 rows3132 (by decide +kernel)

theorem refl370 : ∀ r ∈ rows370, ∃ q ∈ rows3131, MirrorRow r q :=
  reflectRow_reached rows370 rows3131 (by decide +kernel)

theorem refl371 : ∀ r ∈ rows371, ∃ q ∈ rows3130, MirrorRow r q :=
  reflectRow_reached rows371 rows3130 (by decide +kernel)

theorem refl372 : ∀ r ∈ rows372, ∃ q ∈ rows3129, MirrorRow r q :=
  reflectRow_reached rows372 rows3129 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair357 : RangePair 357 358 :=
  onePair 357 (pair_covered ret_all_complete scope ranks357 linked (by decide +kernel) 357 22 (by decide)
    rows357 rows3144 actual357 actual3144 refl357 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check357))

private theorem pair358 : RangePair 358 359 :=
  onePair 358 (pair_covered ret_all_complete scope ranks358 linked (by decide +kernel) 358 22 (by decide)
    rows358 rows3143 actual358 actual3143 refl358 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check358))

private theorem pair359 : RangePair 359 360 :=
  onePair 359 (pair_covered ret_all_complete scope ranks359 linked (by decide +kernel) 359 22 (by decide)
    rows359 rows3142 actual359 actual3142 refl359 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check359))

private theorem pair360 : RangePair 360 361 :=
  onePair 360 (pair_covered ret_all_complete scope ranks360 linked (by decide +kernel) 360 22 (by decide)
    rows360 rows3141 actual360 actual3141 refl360 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check360))

private theorem pair361 : RangePair 361 362 :=
  onePair 361 (pair_covered ret_all_complete scope ranks361 linked (by decide +kernel) 361 22 (by decide)
    rows361 rows3140 actual361 actual3140 refl361 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check361))

private theorem pair362 : RangePair 362 363 :=
  onePair 362 (pair_covered ret_all_complete scope ranks362 linked (by decide +kernel) 362 22 (by decide)
    rows362 rows3139 actual362 actual3139 refl362 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check362))

private theorem pair363 : RangePair 363 364 :=
  onePair 363 (pair_covered ret_all_complete scope ranks363 linked (by decide +kernel) 363 22 (by decide)
    rows363 rows3138 actual363 actual3138 refl363 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check363))

private theorem pair364 : RangePair 364 365 :=
  onePair 364 (pair_covered ret_all_complete scope ranks364 linked (by decide +kernel) 364 22 (by decide)
    rows364 rows3137 actual364 actual3137 refl364 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check364))

private theorem pair365 : RangePair 365 366 :=
  onePair 365 (pair_covered ret_all_complete scope ranks365 linked (by decide +kernel) 365 22 (by decide)
    rows365 rows3136 actual365 actual3136 refl365 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check365))

private theorem pair366 : RangePair 366 367 :=
  onePair 366 (pair_covered ret_all_complete scope ranks366 linked (by decide +kernel) 366 22 (by decide)
    rows366 rows3135 actual366 actual3135 refl366 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check366))

private theorem pair367 : RangePair 367 368 :=
  onePair 367 (pair_covered ret_all_complete scope ranks367 linked (by decide +kernel) 367 22 (by decide)
    rows367 rows3134 actual367 actual3134 refl367 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check367))

private theorem pair368 : RangePair 368 369 :=
  onePair 368 (pair_covered ret_all_complete scope ranks368 linked (by decide +kernel) 368 22 (by decide)
    rows368 rows3133 actual368 actual3133 refl368 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check368))

private theorem pair369 : RangePair 369 370 :=
  onePair 369 (pair_covered ret_all_complete scope ranks369 linked (by decide +kernel) 369 22 (by decide)
    rows369 rows3132 actual369 actual3132 refl369 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check369))

private theorem pair370 : RangePair 370 371 :=
  onePair 370 (pair_covered ret_all_complete scope ranks370 linked (by decide +kernel) 370 22 (by decide)
    rows370 rows3131 actual370 actual3131 refl370 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check370))

private theorem pair371 : RangePair 371 372 :=
  onePair 371 (pair_covered ret_all_complete scope ranks371 linked (by decide +kernel) 371 22 (by decide)
    rows371 rows3130 actual371 actual3130 refl371 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check371))

private theorem pair372 : RangePair 372 373 :=
  onePair 372 (pair_covered ret_all_complete scope ranks372 linked (by decide +kernel) 372 22 (by decide)
    rows372 rows3129 actual372 actual3129 refl372 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check372))

theorem complete : RangePair 357 373 := 
  (joinPair (joinPair (joinPair (joinPair pair357 pair358) (joinPair pair359 pair360)) (joinPair (joinPair pair361 pair362) (joinPair pair363 pair364))) (joinPair (joinPair (joinPair pair365 pair366) (joinPair pair367 pair368)) (joinPair (joinPair pair369 pair370) (joinPair pair371 pair372))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0357_0373
