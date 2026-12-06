import Zimin.F42.BlockCatalogue.UpperBlocks.B0170_0191.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0170_0191
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk3584 {r : LabelGraph.Row} (h : r ∈ r003584) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3712 {r : LabelGraph.Row} (h : r ∈ r003712) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inr (h)))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3840 {r : LabelGraph.Row} (h : r ∈ r003840) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inr (h))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3968 {r : LabelGraph.Row} (h : r ∈ r003968) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inr (h)
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk51712 {r : LabelGraph.Row} (h : r ∈ r051712) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51840 {r : LabelGraph.Row} (h : r ∈ r051840) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk51968 {r : LabelGraph.Row} (h : r ∈ r051968) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52096 {r : LabelGraph.Row} (h : r ∈ r052096) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src170 : rows170 = (r003584.drop 34).take 17 := by decide +kernel
theorem actual170 (r : LabelGraph.Row) (hr : r ∈ rows170) : r ∈ blockRows := by
  rw [src170] at hr
  exact chunk3584 (mem_slice rfl hr)

private theorem src171 : rows171 = (r003584.drop 51).take 25 := by decide +kernel
theorem actual171 (r : LabelGraph.Row) (hr : r ∈ rows171) : r ∈ blockRows := by
  rw [src171] at hr
  exact chunk3584 (mem_slice rfl hr)

private theorem src172 : rows172 = (r003584.drop 76).take 25 := by decide +kernel
theorem actual172 (r : LabelGraph.Row) (hr : r ∈ rows172) : r ∈ blockRows := by
  rw [src172] at hr
  exact chunk3584 (mem_slice rfl hr)

private theorem src173 : rows173 = (r003584.drop 101).take 17 := by decide +kernel
theorem actual173 (r : LabelGraph.Row) (hr : r ∈ rows173) : r ∈ blockRows := by
  rw [src173] at hr
  exact chunk3584 (mem_slice rfl hr)

private theorem src174 : rows174 = (r003584.drop 118).take 10 ++ (r003712.drop 0).take 7 := by decide +kernel
theorem actual174 (r : LabelGraph.Row) (hr : r ∈ rows174) : r ∈ blockRows := by
  rw [src174] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk3584 (mem_slice rfl h)) (fun h => chunk3712 (mem_slice rfl h))

private theorem src175 : rows175 = (r003712.drop 7).take 17 := by decide +kernel
theorem actual175 (r : LabelGraph.Row) (hr : r ∈ rows175) : r ∈ blockRows := by
  rw [src175] at hr
  exact chunk3712 (mem_slice rfl hr)

private theorem src176 : rows176 = (r003712.drop 24).take 17 := by decide +kernel
theorem actual176 (r : LabelGraph.Row) (hr : r ∈ rows176) : r ∈ blockRows := by
  rw [src176] at hr
  exact chunk3712 (mem_slice rfl hr)

private theorem src177 : rows177 = (r003712.drop 41).take 17 := by decide +kernel
theorem actual177 (r : LabelGraph.Row) (hr : r ∈ rows177) : r ∈ blockRows := by
  rw [src177] at hr
  exact chunk3712 (mem_slice rfl hr)

private theorem src178 : rows178 = (r003712.drop 58).take 17 := by decide +kernel
theorem actual178 (r : LabelGraph.Row) (hr : r ∈ rows178) : r ∈ blockRows := by
  rw [src178] at hr
  exact chunk3712 (mem_slice rfl hr)

private theorem src179 : rows179 = (r003712.drop 75).take 17 := by decide +kernel
theorem actual179 (r : LabelGraph.Row) (hr : r ∈ rows179) : r ∈ blockRows := by
  rw [src179] at hr
  exact chunk3712 (mem_slice rfl hr)

private theorem src180 : rows180 = (r003712.drop 92).take 17 := by decide +kernel
theorem actual180 (r : LabelGraph.Row) (hr : r ∈ rows180) : r ∈ blockRows := by
  rw [src180] at hr
  exact chunk3712 (mem_slice rfl hr)

private theorem src181 : rows181 = (r003712.drop 109).take 17 := by decide +kernel
theorem actual181 (r : LabelGraph.Row) (hr : r ∈ rows181) : r ∈ blockRows := by
  rw [src181] at hr
  exact chunk3712 (mem_slice rfl hr)

private theorem src182 : rows182 = (r003712.drop 126).take 2 ++ (r003840.drop 0).take 15 := by decide +kernel
theorem actual182 (r : LabelGraph.Row) (hr : r ∈ rows182) : r ∈ blockRows := by
  rw [src182] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk3712 (mem_slice rfl h)) (fun h => chunk3840 (mem_slice rfl h))

private theorem src183 : rows183 = (r003840.drop 15).take 17 := by decide +kernel
theorem actual183 (r : LabelGraph.Row) (hr : r ∈ rows183) : r ∈ blockRows := by
  rw [src183] at hr
  exact chunk3840 (mem_slice rfl hr)

private theorem src184 : rows184 = (r003840.drop 32).take 25 := by decide +kernel
theorem actual184 (r : LabelGraph.Row) (hr : r ∈ rows184) : r ∈ blockRows := by
  rw [src184] at hr
  exact chunk3840 (mem_slice rfl hr)

private theorem src185 : rows185 = (r003840.drop 57).take 25 := by decide +kernel
theorem actual185 (r : LabelGraph.Row) (hr : r ∈ rows185) : r ∈ blockRows := by
  rw [src185] at hr
  exact chunk3840 (mem_slice rfl hr)

private theorem src186 : rows186 = (r003840.drop 82).take 17 := by decide +kernel
theorem actual186 (r : LabelGraph.Row) (hr : r ∈ rows186) : r ∈ blockRows := by
  rw [src186] at hr
  exact chunk3840 (mem_slice rfl hr)

private theorem src187 : rows187 = (r003840.drop 99).take 25 := by decide +kernel
theorem actual187 (r : LabelGraph.Row) (hr : r ∈ rows187) : r ∈ blockRows := by
  rw [src187] at hr
  exact chunk3840 (mem_slice rfl hr)

private theorem src188 : rows188 = (r003840.drop 124).take 4 ++ (r003968.drop 0).take 21 := by decide +kernel
theorem actual188 (r : LabelGraph.Row) (hr : r ∈ rows188) : r ∈ blockRows := by
  rw [src188] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk3840 (mem_slice rfl h)) (fun h => chunk3968 (mem_slice rfl h))

private theorem src189 : rows189 = (r003968.drop 21).take 17 := by decide +kernel
theorem actual189 (r : LabelGraph.Row) (hr : r ∈ rows189) : r ∈ blockRows := by
  rw [src189] at hr
  exact chunk3968 (mem_slice rfl hr)

private theorem src190 : rows190 = (r003968.drop 38).take 25 := by decide +kernel
theorem actual190 (r : LabelGraph.Row) (hr : r ∈ rows190) : r ∈ blockRows := by
  rw [src190] at hr
  exact chunk3968 (mem_slice rfl hr)

private theorem src3311 : rows3311 = (r051712.drop 71).take 25 := by decide +kernel
theorem actual3311 (r : LabelGraph.Row) (hr : r ∈ rows3311) : r ∈ blockRows := by
  rw [src3311] at hr
  exact chunk51712 (mem_slice rfl hr)

private theorem src3312 : rows3312 = (r051712.drop 96).take 17 := by decide +kernel
theorem actual3312 (r : LabelGraph.Row) (hr : r ∈ rows3312) : r ∈ blockRows := by
  rw [src3312] at hr
  exact chunk51712 (mem_slice rfl hr)

private theorem src3313 : rows3313 = (r051712.drop 113).take 15 ++ (r051840.drop 0).take 10 := by decide +kernel
theorem actual3313 (r : LabelGraph.Row) (hr : r ∈ rows3313) : r ∈ blockRows := by
  rw [src3313] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51712 (mem_slice rfl h)) (fun h => chunk51840 (mem_slice rfl h))

private theorem src3314 : rows3314 = (r051840.drop 10).take 25 := by decide +kernel
theorem actual3314 (r : LabelGraph.Row) (hr : r ∈ rows3314) : r ∈ blockRows := by
  rw [src3314] at hr
  exact chunk51840 (mem_slice rfl hr)

private theorem src3315 : rows3315 = (r051840.drop 35).take 17 := by decide +kernel
theorem actual3315 (r : LabelGraph.Row) (hr : r ∈ rows3315) : r ∈ blockRows := by
  rw [src3315] at hr
  exact chunk51840 (mem_slice rfl hr)

private theorem src3316 : rows3316 = (r051840.drop 52).take 25 := by decide +kernel
theorem actual3316 (r : LabelGraph.Row) (hr : r ∈ rows3316) : r ∈ blockRows := by
  rw [src3316] at hr
  exact chunk51840 (mem_slice rfl hr)

private theorem src3317 : rows3317 = (r051840.drop 77).take 25 := by decide +kernel
theorem actual3317 (r : LabelGraph.Row) (hr : r ∈ rows3317) : r ∈ blockRows := by
  rw [src3317] at hr
  exact chunk51840 (mem_slice rfl hr)

private theorem src3318 : rows3318 = (r051840.drop 102).take 17 := by decide +kernel
theorem actual3318 (r : LabelGraph.Row) (hr : r ∈ rows3318) : r ∈ blockRows := by
  rw [src3318] at hr
  exact chunk51840 (mem_slice rfl hr)

private theorem src3319 : rows3319 = (r051840.drop 119).take 9 ++ (r051968.drop 0).take 8 := by decide +kernel
theorem actual3319 (r : LabelGraph.Row) (hr : r ∈ rows3319) : r ∈ blockRows := by
  rw [src3319] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51840 (mem_slice rfl h)) (fun h => chunk51968 (mem_slice rfl h))

private theorem src3320 : rows3320 = (r051968.drop 8).take 17 := by decide +kernel
theorem actual3320 (r : LabelGraph.Row) (hr : r ∈ rows3320) : r ∈ blockRows := by
  rw [src3320] at hr
  exact chunk51968 (mem_slice rfl hr)

private theorem src3321 : rows3321 = (r051968.drop 25).take 17 := by decide +kernel
theorem actual3321 (r : LabelGraph.Row) (hr : r ∈ rows3321) : r ∈ blockRows := by
  rw [src3321] at hr
  exact chunk51968 (mem_slice rfl hr)

private theorem src3322 : rows3322 = (r051968.drop 42).take 17 := by decide +kernel
theorem actual3322 (r : LabelGraph.Row) (hr : r ∈ rows3322) : r ∈ blockRows := by
  rw [src3322] at hr
  exact chunk51968 (mem_slice rfl hr)

private theorem src3323 : rows3323 = (r051968.drop 59).take 17 := by decide +kernel
theorem actual3323 (r : LabelGraph.Row) (hr : r ∈ rows3323) : r ∈ blockRows := by
  rw [src3323] at hr
  exact chunk51968 (mem_slice rfl hr)

private theorem src3324 : rows3324 = (r051968.drop 76).take 17 := by decide +kernel
theorem actual3324 (r : LabelGraph.Row) (hr : r ∈ rows3324) : r ∈ blockRows := by
  rw [src3324] at hr
  exact chunk51968 (mem_slice rfl hr)

private theorem src3325 : rows3325 = (r051968.drop 93).take 17 := by decide +kernel
theorem actual3325 (r : LabelGraph.Row) (hr : r ∈ rows3325) : r ∈ blockRows := by
  rw [src3325] at hr
  exact chunk51968 (mem_slice rfl hr)

private theorem src3326 : rows3326 = (r051968.drop 110).take 17 := by decide +kernel
theorem actual3326 (r : LabelGraph.Row) (hr : r ∈ rows3326) : r ∈ blockRows := by
  rw [src3326] at hr
  exact chunk51968 (mem_slice rfl hr)

private theorem src3327 : rows3327 = (r051968.drop 127).take 1 ++ (r052096.drop 0).take 16 := by decide +kernel
theorem actual3327 (r : LabelGraph.Row) (hr : r ∈ rows3327) : r ∈ blockRows := by
  rw [src3327] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk51968 (mem_slice rfl h)) (fun h => chunk52096 (mem_slice rfl h))

private theorem src3328 : rows3328 = (r052096.drop 16).take 17 := by decide +kernel
theorem actual3328 (r : LabelGraph.Row) (hr : r ∈ rows3328) : r ∈ blockRows := by
  rw [src3328] at hr
  exact chunk52096 (mem_slice rfl hr)

private theorem src3329 : rows3329 = (r052096.drop 33).take 25 := by decide +kernel
theorem actual3329 (r : LabelGraph.Row) (hr : r ∈ rows3329) : r ∈ blockRows := by
  rw [src3329] at hr
  exact chunk52096 (mem_slice rfl hr)

private theorem src3330 : rows3330 = (r052096.drop 58).take 25 := by decide +kernel
theorem actual3330 (r : LabelGraph.Row) (hr : r ∈ rows3330) : r ∈ blockRows := by
  rw [src3330] at hr
  exact chunk52096 (mem_slice rfl hr)

private theorem src3331 : rows3331 = (r052096.drop 83).take 17 := by decide +kernel
theorem actual3331 (r : LabelGraph.Row) (hr : r ∈ rows3331) : r ∈ blockRows := by
  rw [src3331] at hr
  exact chunk52096 (mem_slice rfl hr)

theorem refl170 : ∀ r ∈ rows170, ∃ q ∈ rows3331, MirrorRow r q :=
  reflectRow_reached rows170 rows3331 (by decide +kernel)

theorem refl171 : ∀ r ∈ rows171, ∃ q ∈ rows3330, MirrorRow r q :=
  reflectRow_reached rows171 rows3330 (by decide +kernel)

theorem refl172 : ∀ r ∈ rows172, ∃ q ∈ rows3329, MirrorRow r q :=
  reflectRow_reached rows172 rows3329 (by decide +kernel)

theorem refl173 : ∀ r ∈ rows173, ∃ q ∈ rows3328, MirrorRow r q :=
  reflectRow_reached rows173 rows3328 (by decide +kernel)

theorem refl174 : ∀ r ∈ rows174, ∃ q ∈ rows3327, MirrorRow r q :=
  reflectRow_reached rows174 rows3327 (by decide +kernel)

theorem refl175 : ∀ r ∈ rows175, ∃ q ∈ rows3326, MirrorRow r q :=
  reflectRow_reached rows175 rows3326 (by decide +kernel)

theorem refl176 : ∀ r ∈ rows176, ∃ q ∈ rows3325, MirrorRow r q :=
  reflectRow_reached rows176 rows3325 (by decide +kernel)

theorem refl177 : ∀ r ∈ rows177, ∃ q ∈ rows3324, MirrorRow r q :=
  reflectRow_reached rows177 rows3324 (by decide +kernel)

theorem refl178 : ∀ r ∈ rows178, ∃ q ∈ rows3323, MirrorRow r q :=
  reflectRow_reached rows178 rows3323 (by decide +kernel)

theorem refl179 : ∀ r ∈ rows179, ∃ q ∈ rows3322, MirrorRow r q :=
  reflectRow_reached rows179 rows3322 (by decide +kernel)

theorem refl180 : ∀ r ∈ rows180, ∃ q ∈ rows3321, MirrorRow r q :=
  reflectRow_reached rows180 rows3321 (by decide +kernel)

theorem refl181 : ∀ r ∈ rows181, ∃ q ∈ rows3320, MirrorRow r q :=
  reflectRow_reached rows181 rows3320 (by decide +kernel)

theorem refl182 : ∀ r ∈ rows182, ∃ q ∈ rows3319, MirrorRow r q :=
  reflectRow_reached rows182 rows3319 (by decide +kernel)

theorem refl183 : ∀ r ∈ rows183, ∃ q ∈ rows3318, MirrorRow r q :=
  reflectRow_reached rows183 rows3318 (by decide +kernel)

theorem refl184 : ∀ r ∈ rows184, ∃ q ∈ rows3317, MirrorRow r q :=
  reflectRow_reached rows184 rows3317 (by decide +kernel)

theorem refl185 : ∀ r ∈ rows185, ∃ q ∈ rows3316, MirrorRow r q :=
  reflectRow_reached rows185 rows3316 (by decide +kernel)

theorem refl186 : ∀ r ∈ rows186, ∃ q ∈ rows3315, MirrorRow r q :=
  reflectRow_reached rows186 rows3315 (by decide +kernel)

theorem refl187 : ∀ r ∈ rows187, ∃ q ∈ rows3314, MirrorRow r q :=
  reflectRow_reached rows187 rows3314 (by decide +kernel)

theorem refl188 : ∀ r ∈ rows188, ∃ q ∈ rows3313, MirrorRow r q :=
  reflectRow_reached rows188 rows3313 (by decide +kernel)

theorem refl189 : ∀ r ∈ rows189, ∃ q ∈ rows3312, MirrorRow r q :=
  reflectRow_reached rows189 rows3312 (by decide +kernel)

theorem refl190 : ∀ r ∈ rows190, ∃ q ∈ rows3311, MirrorRow r q :=
  reflectRow_reached rows190 rows3311 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair170 : RangePair 170 171 :=
  onePair 170 (pair_covered ret_all_complete scope ranks170 linked (by decide +kernel) 170 22 (by decide)
    rows170 rows3331 actual170 actual3331 refl170 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check170))

private theorem pair171 : RangePair 171 172 :=
  onePair 171 (pair_covered ret_all_complete scope ranks171 linked (by decide +kernel) 171 22 (by decide)
    rows171 rows3330 actual171 actual3330 refl171 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check171))

private theorem pair172 : RangePair 172 173 :=
  onePair 172 (pair_covered ret_all_complete scope ranks172 linked (by decide +kernel) 172 22 (by decide)
    rows172 rows3329 actual172 actual3329 refl172 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check172))

private theorem pair173 : RangePair 173 174 :=
  onePair 173 (pair_covered ret_all_complete scope ranks173 linked (by decide +kernel) 173 22 (by decide)
    rows173 rows3328 actual173 actual3328 refl173 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check173))

private theorem pair174 : RangePair 174 175 :=
  onePair 174 (pair_covered ret_all_complete scope ranks174 linked (by decide +kernel) 174 22 (by decide)
    rows174 rows3327 actual174 actual3327 refl174 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check174))

private theorem pair175 : RangePair 175 176 :=
  onePair 175 (pair_covered ret_all_complete scope ranks175 linked (by decide +kernel) 175 22 (by decide)
    rows175 rows3326 actual175 actual3326 refl175 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check175))

private theorem pair176 : RangePair 176 177 :=
  onePair 176 (pair_covered ret_all_complete scope ranks176 linked (by decide +kernel) 176 22 (by decide)
    rows176 rows3325 actual176 actual3325 refl176 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check176))

private theorem pair177 : RangePair 177 178 :=
  onePair 177 (pair_covered ret_all_complete scope ranks177 linked (by decide +kernel) 177 22 (by decide)
    rows177 rows3324 actual177 actual3324 refl177 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check177))

private theorem pair178 : RangePair 178 179 :=
  onePair 178 (pair_covered ret_all_complete scope ranks178 linked (by decide +kernel) 178 22 (by decide)
    rows178 rows3323 actual178 actual3323 refl178 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check178))

private theorem pair179 : RangePair 179 180 :=
  onePair 179 (pair_covered ret_all_complete scope ranks179 linked (by decide +kernel) 179 22 (by decide)
    rows179 rows3322 actual179 actual3322 refl179 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check179))

private theorem pair180 : RangePair 180 181 :=
  onePair 180 (pair_covered ret_all_complete scope ranks180 linked (by decide +kernel) 180 22 (by decide)
    rows180 rows3321 actual180 actual3321 refl180 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check180))

private theorem pair181 : RangePair 181 182 :=
  onePair 181 (pair_covered ret_all_complete scope ranks181 linked (by decide +kernel) 181 22 (by decide)
    rows181 rows3320 actual181 actual3320 refl181 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check181))

private theorem pair182 : RangePair 182 183 :=
  onePair 182 (pair_covered ret_all_complete scope ranks182 linked (by decide +kernel) 182 22 (by decide)
    rows182 rows3319 actual182 actual3319 refl182 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check182))

private theorem pair183 : RangePair 183 184 :=
  onePair 183 (pair_covered ret_all_complete scope ranks183 linked (by decide +kernel) 183 22 (by decide)
    rows183 rows3318 actual183 actual3318 refl183 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check183))

private theorem pair184 : RangePair 184 185 :=
  onePair 184 (pair_covered ret_all_complete scope ranks184 linked (by decide +kernel) 184 22 (by decide)
    rows184 rows3317 actual184 actual3317 refl184 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check184))

private theorem pair185 : RangePair 185 186 :=
  onePair 185 (pair_covered ret_all_complete scope ranks185 linked (by decide +kernel) 185 22 (by decide)
    rows185 rows3316 actual185 actual3316 refl185 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check185))

private theorem pair186 : RangePair 186 187 :=
  onePair 186 (pair_covered ret_all_complete scope ranks186 linked (by decide +kernel) 186 22 (by decide)
    rows186 rows3315 actual186 actual3315 refl186 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check186))

private theorem pair187 : RangePair 187 188 :=
  onePair 187 (pair_covered ret_all_complete scope ranks187 linked (by decide +kernel) 187 22 (by decide)
    rows187 rows3314 actual187 actual3314 refl187 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check187))

private theorem pair188 : RangePair 188 189 :=
  onePair 188 (pair_covered ret_all_complete scope ranks188 linked (by decide +kernel) 188 22 (by decide)
    rows188 rows3313 actual188 actual3313 refl188 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check188))

private theorem pair189 : RangePair 189 190 :=
  onePair 189 (pair_covered ret_all_complete scope ranks189 linked (by decide +kernel) 189 22 (by decide)
    rows189 rows3312 actual189 actual3312 refl189 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check189))

private theorem pair190 : RangePair 190 191 :=
  onePair 190 (pair_covered ret_all_complete scope ranks190 linked (by decide +kernel) 190 22 (by decide)
    rows190 rows3311 actual190 actual3311 refl190 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check190))

theorem complete : RangePair 170 191 := 
  (joinPair (joinPair (joinPair (joinPair pair170 pair171) (joinPair pair172 (joinPair pair173 pair174))) (joinPair (joinPair pair175 pair176) (joinPair pair177 (joinPair pair178 pair179)))) (joinPair (joinPair (joinPair pair180 pair181) (joinPair pair182 (joinPair pair183 pair184))) (joinPair (joinPair pair185 (joinPair pair186 pair187)) (joinPair pair188 (joinPair pair189 pair190)))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0170_0191
