import Zimin.F42.BlockCatalogue.RetBlocks
import Zimin.F42.BlockCatalogue.RetTable

/-! Compose the rank-by-rank computations into the return-table assertions of Finite fact 4.6.
The same semantic result is available through the flat lists and the executable tree. -/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

namespace ReturnBlock.Checked

variable {nd nr : ℕ} {b : ReturnBlock} (h : ReturnBlock.Checked 0 3502 nd nr b)

include h

theorem semantic_entry {i : ℕ} (hi : i < 3502) : ∃ e : ReturnEntry, ExactReturns i e ∧
    b.raw.getD i [] = e.loops ∧ b.first.getD i [] = e.returns i ∧ b.lookup i = e.returns i := by
  obtain ⟨e, he, hd, hf, hl⟩ := h.entry i hi
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact checkRankReturns_sound (by simpa using he)
  · exact hd
  · simpa using hf
  · simpa using hl

theorem dist_iff (i : ℕ) (hi : i < 3502) (d : ℕ) :
    Dist (dict.lab i) d ↔ d ∈ (b.raw.getD i []).map Prod.fst := by
  obtain ⟨e, he, hd, _⟩ := h.semantic_entry hi
  rw [hd]
  exact he.dist_iff d

theorem ret_iff (i : ℕ) (hi : i < 3502) (d : ℕ) :
    Ret (dict.lab i) d ↔ d ∈ (b.first.getD i []).map Prod.fst := by
  obtain ⟨e, he, _, hr, _⟩ := h.semantic_entry hi
  rw [hr]
  exact he.ret_iff d

theorem dist_loop_sound (i : ℕ) (hi : i < 3502) (row : ℕ × List NTri) (hm : row ∈ b.raw.getD i []) :
    ∃ T, IsLoop (dict.lab i) row.1 T ∧ T.map (encT dict) = row.2 := by
  obtain ⟨e, he, hd, _⟩ := h.semantic_entry hi
  exact he.loop_of_mem row (hd ▸ hm)

theorem ret_sound (i : ℕ) (hi : i < 3502) (row : ℕ × List NTri) (hm : row ∈ b.first.getD i []) :
    ∃ T, Ret (dict.lab i) row.1 ∧ IsLoop (dict.lab i) row.1 T ∧ T.map (encT dict) = row.2 := by
  obtain ⟨e, he, _, hf, _⟩ := h.semantic_entry hi
  obtain ⟨hr, T, hT, hc⟩ := (he.ret_with_loop_iff row.1 row.2).mp (hf ▸ hm)
  exact ⟨T, hr, hT, hc⟩

theorem ret_complete (z : Word) (hz : FactorMinimal3 z) (d : ℕ) (T : List Tri) (hr : Ret z d)
    (hT : IsLoop z d T) : (d, T.map (encT dict)) ∈ b.first.getD (dict.rk z) [] := by
  have hi := dict.rk_lt z hz
  obtain ⟨e, he, _, hf, _⟩ := h.semantic_entry hi
  rw [hf, he.ret_with_loop_iff, dict.lab_rk _ hz]
  exact ⟨hr, T, hT, rfl⟩

theorem loops_nodup (i : ℕ) (hi : i < 3502) :
    ((b.raw.getD i []).map Prod.fst).Nodup ∧ ((b.first.getD i []).map Prod.fst).Nodup := by
  obtain ⟨e, he, hd, hf, _⟩ := h.semantic_entry hi
  rw [hd, hf]
  exact ⟨he.dist_nodup, he.ret_nodup⟩

theorem lookup_eq (i : ℕ) (hi : i < 3502) : b.lookup i = b.first.getD i [] := by
  obtain ⟨e, _, _, hf, hl⟩ := h.semantic_entry hi
  exact hl.trans hf.symm

theorem lookup_complete : RetCompleteOn dict (List.range 3502) b.lookup := by
  intro i hi d T hr hT
  have hi' := List.mem_range.mp hi
  rw [h.lookup_eq i hi']
  obtain ⟨e, he, _, hf, _⟩ := h.semantic_entry hi'
  rw [hf, he.ret_with_loop_iff]
  exact ⟨hr, T, hT, rfl⟩

end ReturnBlock.Checked
end Zimin.F42.BlockCatalogue
