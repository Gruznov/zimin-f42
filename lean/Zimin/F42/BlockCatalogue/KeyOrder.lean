import Zimin.F42.BlockCatalogue.BlockRowChecks
import Zimin.F42.BlockCatalogue.EntryDictionary
import Zimin.F42.LabelGraph.Numeric

/-! A semantic key fixes the numerical endpoints and its sorted resource list.
Strict order then fixes the entire row, including its signed weight. -/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

private instance : IsTrans LabelGraph.Row RowLt where
  trans x y z hxy hyz := by
    rcases hxy with h | ⟨e, h | ⟨d, l⟩⟩ <;> rcases hyz with h' | ⟨e', h' | ⟨d', l'⟩⟩
    all_goals try exact Or.inl (by omega)
    all_goals try exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    exact Or.inr ⟨e.trans e', Or.inr ⟨d.trans d', List.lex_lt.mpr (lt_trans (List.lex_lt.mp l) (List.lex_lt.mp l'))⟩⟩

private theorem lab_injective {i j : ℕ} (hi : i < 3502) (hj : j < 3502)
    (h : dict.lab i = dict.lab j) : i = j :=
  (dict.rk_lab i hi).symm.trans ((congrArg dict.rk h).trans (dict.rk_lab j hj))

private theorem mem_of_same_key {r s : LabelGraph.Row} {k : Word × Option Word × (Word → Prop)}
    (hr : r ∈ blockRows) (hs : s ∈ blockRows) (rk : RowKey dict r k) (sk : RowKey dict s k)
    {i : ℕ} (hi : i ∈ r.labels) : i ∈ s.labels := by
  have h := (rk.2.2 (dict.lab i)).2 ⟨i, hi, rfl⟩
  obtain ⟨j, hj, eq⟩ := (sk.2.2 _).1 h
  exact lab_injective ((blockRows_labels _ hs).1 _ hj) ((blockRows_labels _ hr).1 _ hi) eq ▸ hj

private theorem no_lt_same {r s : LabelGraph.Row} (ha : r.src = s.src) (hb : r.dst = s.dst)
    (hl : r.labels = s.labels) : ¬ RowLt r s := by
  rintro (h | ⟨_, h | ⟨_, h⟩⟩)
  · omega
  · omega
  · exact (ne_of_lt (List.lex_lt.mp h)) hl

/-- In a strictly sorted export two rows with the same canonical word key coincide. -/
theorem rowKey_unique_of_order (order : blockRows.Chain' RowLt)
    (labels : ∀ r ∈ blockRows, r.labels.Chain' (· < ·))
    {r s : LabelGraph.Row} {k : Word × Option Word × (Word → Prop)}
    (hr : r ∈ blockRows) (hs : s ∈ blockRows) (rk : RowKey dict r k) (sk : RowKey dict s k) : r = s := by
  obtain ⟨hri, hrlo, hrhi, _⟩ := blockRows_shape _ hr
  obtain ⟨hsi, hslo, hshi, _⟩ := blockRows_shape _ hs
  have ha := lab_injective hri hsi (rk.1.symm.trans sk.1)
  have hb' := lab_injective (i := r.dst - 3502) (j := s.dst - 3502) (by omega) (by omega)
    (Option.some.inj (rk.2.1.symm.trans sk.2.1))
  have hb : r.dst = s.dst := by omega
  have pm := (List.perm_ext_iff_of_nodup (blockRows_labels _ hr).2 (blockRows_labels _ hs).2).mpr
    (fun i => ⟨fun hi => mem_of_same_key hr hs rk sk hi, fun hi => mem_of_same_key hs hr sk rk hi⟩)
  have hl := List.Perm.eq_of_sorted (le := fun a b : ℕ => a < b) (fun _ _ _ _ h h' => by omega)
    (List.chain'_iff_pairwise.mp (labels _ hr)) (List.chain'_iff_pairwise.mp (labels _ hs)) pm
  obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j, hj, ej⟩ := List.mem_iff_getElem.mp hs
  have hp := List.pairwise_iff_getElem.mp (List.chain'_iff_pairwise.mp order)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (no_lt_same ha hb hl (ei ▸ ej ▸ hp i j hi hj hij))
  · subst j; exact ei.symm.trans ej
  · exact False.elim (no_lt_same ha.symm hb.symm hl.symm (ej ▸ ei ▸ hp j i hj hi hij))

/-- Natural weight selected by its word key in the numerical export. -/
noncomputable def lamN (N : Numbering) (k : Word × Option Word × (Word → Prop)) : ℕ := by
  classical
  exact if h : ∃ r ∈ blockRows, RowKey N r k then h.choose.weight.toNat else 0

end Zimin.F42.BlockCatalogue
