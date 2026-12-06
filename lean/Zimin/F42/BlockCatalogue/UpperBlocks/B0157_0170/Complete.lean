import Zimin.F42.BlockCatalogue.UpperBlocks.B0157_0170.Checked
import Zimin.F42.BlockCatalogue.UpperConcreteBatch
import Zimin.F42.BlockCatalogue.RetFact

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.BlockCatalogue.UpperBlocks.B0157_0170
open Zimin.F42 Zimin.F42.LabelGraph FastCover 

private theorem chunk3200 {r : LabelGraph.Row} (h : r ∈ r003200) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3328 {r : LabelGraph.Row} (h : r ∈ r003328) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3456 {r : LabelGraph.Row} (h : r ∈ r003456) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk3584 {r : LabelGraph.Row} (h : r ∈ r003584) : r ∈ blockRows := by
  have hs : r ∈ seg000000 := by
    simp only [seg000000, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (h))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hs)))))))))))))

private theorem chunk52096 {r : LabelGraph.Row} (h : r ∈ r052096) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52224 {r : LabelGraph.Row} (h : r ∈ r052224) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52352 {r : LabelGraph.Row} (h : r ∈ r052352) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem chunk52480 {r : LabelGraph.Row} (h : r ∈ r052480) : r ∈ blockRows := by
  have hs : r ∈ seg049152 := by
    simp only [seg049152, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  simp only [blockRows, List.mem_append]
  exact Or.inl (Or.inr (hs))

private theorem src157 : rows157 = (r003200.drop 117).take 11 ++ (r003328.drop 0).take 14 := by decide +kernel
theorem actual157 (r : LabelGraph.Row) (hr : r ∈ rows157) : r ∈ blockRows := by
  rw [src157] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk3200 (mem_slice rfl h)) (fun h => chunk3328 (mem_slice rfl h))

private theorem src158 : rows158 = (r003328.drop 14).take 25 := by decide +kernel
theorem actual158 (r : LabelGraph.Row) (hr : r ∈ rows158) : r ∈ blockRows := by
  rw [src158] at hr
  exact chunk3328 (mem_slice rfl hr)

private theorem src159 : rows159 = (r003328.drop 39).take 25 := by decide +kernel
theorem actual159 (r : LabelGraph.Row) (hr : r ∈ rows159) : r ∈ blockRows := by
  rw [src159] at hr
  exact chunk3328 (mem_slice rfl hr)

private theorem src160 : rows160 = (r003328.drop 64).take 25 := by decide +kernel
theorem actual160 (r : LabelGraph.Row) (hr : r ∈ rows160) : r ∈ blockRows := by
  rw [src160] at hr
  exact chunk3328 (mem_slice rfl hr)

private theorem src161 : rows161 = (r003328.drop 89).take 17 := by decide +kernel
theorem actual161 (r : LabelGraph.Row) (hr : r ∈ rows161) : r ∈ blockRows := by
  rw [src161] at hr
  exact chunk3328 (mem_slice rfl hr)

private theorem src162 : rows162 = (r003328.drop 106).take 22 ++ (r003456.drop 0).take 3 := by decide +kernel
theorem actual162 (r : LabelGraph.Row) (hr : r ∈ rows162) : r ∈ blockRows := by
  rw [src162] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk3328 (mem_slice rfl h)) (fun h => chunk3456 (mem_slice rfl h))

private theorem src163 : rows163 = (r003456.drop 3).take 25 := by decide +kernel
theorem actual163 (r : LabelGraph.Row) (hr : r ∈ rows163) : r ∈ blockRows := by
  rw [src163] at hr
  exact chunk3456 (mem_slice rfl hr)

private theorem src164 : rows164 = (r003456.drop 28).take 17 := by decide +kernel
theorem actual164 (r : LabelGraph.Row) (hr : r ∈ rows164) : r ∈ blockRows := by
  rw [src164] at hr
  exact chunk3456 (mem_slice rfl hr)

private theorem src165 : rows165 = (r003456.drop 45).take 25 := by decide +kernel
theorem actual165 (r : LabelGraph.Row) (hr : r ∈ rows165) : r ∈ blockRows := by
  rw [src165] at hr
  exact chunk3456 (mem_slice rfl hr)

private theorem src166 : rows166 = (r003456.drop 70).take 25 := by decide +kernel
theorem actual166 (r : LabelGraph.Row) (hr : r ∈ rows166) : r ∈ blockRows := by
  rw [src166] at hr
  exact chunk3456 (mem_slice rfl hr)

private theorem src167 : rows167 = (r003456.drop 95).take 17 := by decide +kernel
theorem actual167 (r : LabelGraph.Row) (hr : r ∈ rows167) : r ∈ blockRows := by
  rw [src167] at hr
  exact chunk3456 (mem_slice rfl hr)

private theorem src168 : rows168 = (r003456.drop 112).take 16 ++ (r003584.drop 0).take 9 := by decide +kernel
theorem actual168 (r : LabelGraph.Row) (hr : r ∈ rows168) : r ∈ blockRows := by
  rw [src168] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk3456 (mem_slice rfl h)) (fun h => chunk3584 (mem_slice rfl h))

private theorem src169 : rows169 = (r003584.drop 9).take 25 := by decide +kernel
theorem actual169 (r : LabelGraph.Row) (hr : r ∈ rows169) : r ∈ blockRows := by
  rw [src169] at hr
  exact chunk3584 (mem_slice rfl hr)

private theorem src3332 : rows3332 = (r052096.drop 100).take 25 := by decide +kernel
theorem actual3332 (r : LabelGraph.Row) (hr : r ∈ rows3332) : r ∈ blockRows := by
  rw [src3332] at hr
  exact chunk52096 (mem_slice rfl hr)

private theorem src3333 : rows3333 = (r052096.drop 125).take 3 ++ (r052224.drop 0).take 22 := by decide +kernel
theorem actual3333 (r : LabelGraph.Row) (hr : r ∈ rows3333) : r ∈ blockRows := by
  rw [src3333] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52096 (mem_slice rfl h)) (fun h => chunk52224 (mem_slice rfl h))

private theorem src3334 : rows3334 = (r052224.drop 22).take 17 := by decide +kernel
theorem actual3334 (r : LabelGraph.Row) (hr : r ∈ rows3334) : r ∈ blockRows := by
  rw [src3334] at hr
  exact chunk52224 (mem_slice rfl hr)

private theorem src3335 : rows3335 = (r052224.drop 39).take 25 := by decide +kernel
theorem actual3335 (r : LabelGraph.Row) (hr : r ∈ rows3335) : r ∈ blockRows := by
  rw [src3335] at hr
  exact chunk52224 (mem_slice rfl hr)

private theorem src3336 : rows3336 = (r052224.drop 64).take 25 := by decide +kernel
theorem actual3336 (r : LabelGraph.Row) (hr : r ∈ rows3336) : r ∈ blockRows := by
  rw [src3336] at hr
  exact chunk52224 (mem_slice rfl hr)

private theorem src3337 : rows3337 = (r052224.drop 89).take 17 := by decide +kernel
theorem actual3337 (r : LabelGraph.Row) (hr : r ∈ rows3337) : r ∈ blockRows := by
  rw [src3337] at hr
  exact chunk52224 (mem_slice rfl hr)

private theorem src3338 : rows3338 = (r052224.drop 106).take 22 ++ (r052352.drop 0).take 3 := by decide +kernel
theorem actual3338 (r : LabelGraph.Row) (hr : r ∈ rows3338) : r ∈ blockRows := by
  rw [src3338] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52224 (mem_slice rfl h)) (fun h => chunk52352 (mem_slice rfl h))

private theorem src3339 : rows3339 = (r052352.drop 3).take 25 := by decide +kernel
theorem actual3339 (r : LabelGraph.Row) (hr : r ∈ rows3339) : r ∈ blockRows := by
  rw [src3339] at hr
  exact chunk52352 (mem_slice rfl hr)

private theorem src3340 : rows3340 = (r052352.drop 28).take 17 := by decide +kernel
theorem actual3340 (r : LabelGraph.Row) (hr : r ∈ rows3340) : r ∈ blockRows := by
  rw [src3340] at hr
  exact chunk52352 (mem_slice rfl hr)

private theorem src3341 : rows3341 = (r052352.drop 45).take 25 := by decide +kernel
theorem actual3341 (r : LabelGraph.Row) (hr : r ∈ rows3341) : r ∈ blockRows := by
  rw [src3341] at hr
  exact chunk52352 (mem_slice rfl hr)

private theorem src3342 : rows3342 = (r052352.drop 70).take 25 := by decide +kernel
theorem actual3342 (r : LabelGraph.Row) (hr : r ∈ rows3342) : r ∈ blockRows := by
  rw [src3342] at hr
  exact chunk52352 (mem_slice rfl hr)

private theorem src3343 : rows3343 = (r052352.drop 95).take 25 := by decide +kernel
theorem actual3343 (r : LabelGraph.Row) (hr : r ∈ rows3343) : r ∈ blockRows := by
  rw [src3343] at hr
  exact chunk52352 (mem_slice rfl hr)

private theorem src3344 : rows3344 = (r052352.drop 120).take 8 ++ (r052480.drop 0).take 17 := by decide +kernel
theorem actual3344 (r : LabelGraph.Row) (hr : r ∈ rows3344) : r ∈ blockRows := by
  rw [src3344] at hr
  exact (List.mem_append.mp hr).elim (fun h => chunk52352 (mem_slice rfl h)) (fun h => chunk52480 (mem_slice rfl h))

theorem refl157 : ∀ r ∈ rows157, ∃ q ∈ rows3344, MirrorRow r q :=
  reflectRow_reached rows157 rows3344 (by decide +kernel)

theorem refl158 : ∀ r ∈ rows158, ∃ q ∈ rows3343, MirrorRow r q :=
  reflectRow_reached rows158 rows3343 (by decide +kernel)

theorem refl159 : ∀ r ∈ rows159, ∃ q ∈ rows3342, MirrorRow r q :=
  reflectRow_reached rows159 rows3342 (by decide +kernel)

theorem refl160 : ∀ r ∈ rows160, ∃ q ∈ rows3341, MirrorRow r q :=
  reflectRow_reached rows160 rows3341 (by decide +kernel)

theorem refl161 : ∀ r ∈ rows161, ∃ q ∈ rows3340, MirrorRow r q :=
  reflectRow_reached rows161 rows3340 (by decide +kernel)

theorem refl162 : ∀ r ∈ rows162, ∃ q ∈ rows3339, MirrorRow r q :=
  reflectRow_reached rows162 rows3339 (by decide +kernel)

theorem refl163 : ∀ r ∈ rows163, ∃ q ∈ rows3338, MirrorRow r q :=
  reflectRow_reached rows163 rows3338 (by decide +kernel)

theorem refl164 : ∀ r ∈ rows164, ∃ q ∈ rows3337, MirrorRow r q :=
  reflectRow_reached rows164 rows3337 (by decide +kernel)

theorem refl165 : ∀ r ∈ rows165, ∃ q ∈ rows3336, MirrorRow r q :=
  reflectRow_reached rows165 rows3336 (by decide +kernel)

theorem refl166 : ∀ r ∈ rows166, ∃ q ∈ rows3335, MirrorRow r q :=
  reflectRow_reached rows166 rows3335 (by decide +kernel)

theorem refl167 : ∀ r ∈ rows167, ∃ q ∈ rows3334, MirrorRow r q :=
  reflectRow_reached rows167 rows3334 (by decide +kernel)

theorem refl168 : ∀ r ∈ rows168, ∃ q ∈ rows3333, MirrorRow r q :=
  reflectRow_reached rows168 rows3333 (by decide +kernel)

theorem refl169 : ∀ r ∈ rows169, ∃ q ∈ rows3332, MirrorRow r q :=
  reflectRow_reached rows169 rows3332 (by decide +kernel)

theorem linked : linksBoth scope retLookup rt = true := by decide +kernel
private theorem pair157 : RangePair 157 158 :=
  onePair 157 (pair_covered ret_all_complete scope ranks157 linked (by decide +kernel) 157 22 (by decide)
    rows157 rows3344 actual157 actual3344 refl157 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check157))

private theorem pair158 : RangePair 158 159 :=
  onePair 158 (pair_covered ret_all_complete scope ranks158 linked (by decide +kernel) 158 22 (by decide)
    rows158 rows3343 actual158 actual3343 refl158 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check158))

private theorem pair159 : RangePair 159 160 :=
  onePair 159 (pair_covered ret_all_complete scope ranks159 linked (by decide +kernel) 159 22 (by decide)
    rows159 rows3342 actual159 actual3342 refl159 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check159))

private theorem pair160 : RangePair 160 161 :=
  onePair 160 (pair_covered ret_all_complete scope ranks160 linked (by decide +kernel) 160 22 (by decide)
    rows160 rows3341 actual160 actual3341 refl160 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check160))

private theorem pair161 : RangePair 161 162 :=
  onePair 161 (pair_covered ret_all_complete scope ranks161 linked (by decide +kernel) 161 22 (by decide)
    rows161 rows3340 actual161 actual3340 refl161 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check161))

private theorem pair162 : RangePair 162 163 :=
  onePair 162 (pair_covered ret_all_complete scope ranks162 linked (by decide +kernel) 162 22 (by decide)
    rows162 rows3339 actual162 actual3339 refl162 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check162))

private theorem pair163 : RangePair 163 164 :=
  onePair 163 (pair_covered ret_all_complete scope ranks163 linked (by decide +kernel) 163 22 (by decide)
    rows163 rows3338 actual163 actual3338 refl163 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check163))

private theorem pair164 : RangePair 164 165 :=
  onePair 164 (pair_covered ret_all_complete scope ranks164 linked (by decide +kernel) 164 22 (by decide)
    rows164 rows3337 actual164 actual3337 refl164 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check164))

private theorem pair165 : RangePair 165 166 :=
  onePair 165 (pair_covered ret_all_complete scope ranks165 linked (by decide +kernel) 165 22 (by decide)
    rows165 rows3336 actual165 actual3336 refl165 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check165))

private theorem pair166 : RangePair 166 167 :=
  onePair 166 (pair_covered ret_all_complete scope ranks166 linked (by decide +kernel) 166 22 (by decide)
    rows166 rows3335 actual166 actual3335 refl166 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check166))

private theorem pair167 : RangePair 167 168 :=
  onePair 167 (pair_covered ret_all_complete scope ranks167 linked (by decide +kernel) 167 22 (by decide)
    rows167 rows3334 actual167 actual3334 refl167 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check167))

private theorem pair168 : RangePair 168 169 :=
  onePair 168 (pair_covered ret_all_complete scope ranks168 linked (by decide +kernel) 168 22 (by decide)
    rows168 rows3333 actual168 actual3333 refl168 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check168))

private theorem pair169 : RangePair 169 170 :=
  onePair 169 (pair_covered ret_all_complete scope ranks169 linked (by decide +kernel) 169 22 (by decide)
    rows169 rows3332 actual169 actual3332 refl169 (by simpa only [runtimeCap_eq, runtimeLen_eq] using check169))

theorem complete : RangePair 157 170 := 
  (joinPair (joinPair (joinPair pair157 (joinPair pair158 pair159)) (joinPair pair160 (joinPair pair161 pair162))) (joinPair (joinPair pair163 (joinPair pair164 pair165)) (joinPair (joinPair pair166 pair167) (joinPair pair168 pair169))))

end Zimin.F42.BlockCatalogue.UpperBlocks.B0157_0170
