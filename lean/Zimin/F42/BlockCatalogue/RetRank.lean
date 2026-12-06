import Zimin.F42.BlockCatalogue.RetCheck
import Zimin.F42.BlockCatalogue.RetLinks

/-! Each dictionary rank has candidate loops for *all* period distances, including repetitions
that return early. Kernel validation and the first-return filter identify the two sets in Finite fact 4.6. -/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

/-- The label at a claimed rank and its loops in strictly increasing distance order. -/
structure ReturnEntry where
  word : Word
  loops : List (ℕ × List NTri)

/-- Keep just the loops with no earlier target equal to the starting word. -/
def numericFirst (i : ℕ) (ts : List NTri) : Bool :=
  ts.dropLast.all fun t => decide (t.2.1 ≠ i)

def ReturnEntry.returns (e : ReturnEntry) (i : ℕ) : List (ℕ × List NTri) :=
  e.loops.filter fun row => numericFirst i row.2

/-- The canonical dictionary must recognize the word at the claimed rank. The candidate rows must
list exactly the bounded period distances in order, and each row must encode the actual word scan. -/
def checkRankReturns (i : ℕ) (e : ReturnEntry) : Bool :=
  LabelTables.isR (LabelTables.RTrie.find LabelTables.rdict e.word) i &&
    (decide (e.loops.map Prod.fst =
        (List.range (e.word.length + 1)).filter (distB e.word)) &&
      e.loops.all fun row =>
        let L := rowLinks e.word row.1 row.2
        checkLoopRaw e.word row.1 L row.2 && decide (numericFirst i row.2 = noEarly e.word L))

/-- The semantic guarantees available once one rank's certificate passes. -/
structure ExactReturns (i : ℕ) (e : ReturnEntry) : Prop where
  rank_lt : i < 3502
  lab_eq : dict.lab i = e.word
  dist_iff : ∀ d, Dist (dict.lab i) d ↔ d ∈ e.loops.map Prod.fst
  ret_iff : ∀ d, Ret (dict.lab i) d ↔ d ∈ (e.returns i).map Prod.fst
  loop_of_mem : ∀ row ∈ e.loops, ∃ T, IsLoop (dict.lab i) row.1 T ∧ T.map (encT dict) = row.2
  ret_with_loop_iff : ∀ d ts, (d, ts) ∈ e.returns i ↔ Ret (dict.lab i) d ∧
    ∃ T, IsLoop (dict.lab i) d T ∧ T.map (encT dict) = ts
  dist_nodup : (e.loops.map Prod.fst).Nodup
  ret_nodup : ((e.returns i).map Prod.fst).Nodup

theorem checkRankReturns_sound {i : ℕ} {e : ReturnEntry} (hc : checkRankReturns i e = true) :
    ExactReturns i e := by
  simp only [checkRankReturns, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  obtain ⟨hlook, hdist, hraw⟩ := hc
  obtain ⟨a, hf, hr⟩ := LabelTables.isR_sound hlook
  have hf' := LabelTables.find_rank LabelTables.Rank.forget_eq LabelTables.Rank.ann_ok hf
  have hi : i < 3502 := hr ▸ hf'.1.trans_eq LabelDictionary.labels_length
  have hword : dict.lab i = e.word := hr ▸ hf'.2.1
  have hz : FactorMinimal3 e.word := hword ▸ dict.lab_minimal i hi
  have hd (d : ℕ) : Dist e.word d ↔ d ∈ e.loops.map Prod.fst := by
    rw [hdist, List.mem_filter, List.mem_range, distB_iff]
    exact ⟨fun h => ⟨Nat.lt_succ_of_le (dist_bounds hz h).2, h⟩, And.right⟩
  have checked (row) (hm : row ∈ e.loops) :=
    checkLoopRaw_sound hz ((hd row.1).mpr (List.mem_map_of_mem (f := Prod.fst) hm)) (hraw row hm).1
  have hkeep (r) (hr : r ∈ e.loops) : r ∈ e.returns i ↔ Ret e.word r.1 := by
    rw [ReturnEntry.returns, List.mem_filter, (hraw r hr).2, noEarly_iff_ret (checked r hr).1]
    exact ⟨And.right, fun h => ⟨hr, h⟩⟩
  have hrange (d : ℕ) : Ret e.word d ↔ d ∈ (e.returns i).map Prod.fst := by
    constructor
    · intro hret
      have hcopy := hret
      obtain ⟨_, hloop, _⟩ := hcopy
      obtain ⟨r, hmem, heq⟩ := List.mem_map.mp ((hd d).mp hloop.2.1)
      exact List.mem_map.mpr ⟨r, (hkeep r hmem).mpr (heq.symm ▸ hret), heq⟩
    · intro hmem
      obtain ⟨r, hr, heq⟩ := List.mem_map.mp hmem
      exact heq ▸ (hkeep r (List.mem_filter.mp hr).1).mp hr
  have hnd : (e.loops.map Prod.fst).Nodup := by rw [hdist]; exact List.nodup_range.filter _
  refine ⟨hi, hword, hword.symm ▸ hd, hword.symm ▸ hrange, ?_, ?_, hnd, ?_⟩
  · intro r hm
    rw [hword]
    exact ⟨_, checked r hm⟩
  · intro d ts
    rw [hword]
    constructor
    · intro hr
      have hm := (List.mem_filter.mp hr).1
      exact ⟨(hkeep _ hm).mp hr, _, checked _ hm⟩
    · rintro ⟨hret, T, hT, ht⟩
      obtain ⟨⟨k, ss⟩, hm, heq⟩ := List.mem_map.mp ((hd d).mp hT.2.1)
      change k = d at heq
      subst k
      obtain ⟨hl, he⟩ := checked _ hm
      have hu := (loop_exists_unique hz hT.2.1).unique hT hl
      have hs : ts = ss := ht.symm.trans ((congrArg (List.map (encT dict)) hu).trans he)
      rw [hs]
      exact (hkeep _ hm).mpr hret
  · exact hnd.sublist (List.filter_sublist.map Prod.fst)

end Zimin.F42.BlockCatalogue
