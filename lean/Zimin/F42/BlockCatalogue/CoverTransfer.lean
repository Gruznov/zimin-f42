import Zimin.F42.BlockCatalogue.KeyOrder
import Zimin.F42.BlockCatalogue.BlockOrder.All
import Zimin.F42.LabelGraph.Concrete
import Zimin.F42.Z3Tree.FullTree

/-!
Composition for the weighted graph. Catalogue coverage (`CoversBlocks`) is a hypothesis here; `catalogue_covers`
in `UpperBound.lean` proves it.
-/
namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

abbrev CoversBlocks (κ : Word → ℕ) : Prop :=
  ∀ {x : Word} {W : List Step}, IsBlockWalk κ x W →
    ∃ r ∈ blockRows, RowKey dict r (key x W) ∧ (advance W : ℤ) ≤ r.weight

theorem rowKey_unique {r s : LabelGraph.Row} {k : Word × Option Word × (Word → Prop)}
    (hr : r ∈ blockRows) (hs : s ∈ blockRows) (rk : RowKey dict r k) (sk : RowKey dict s k) : r = s :=
  rowKey_unique_of_order rows_keys_strict.1 rows_keys_strict.2 hr hs rk sk

theorem lamN_of_row {k : Word × Option Word × (Word → Prop)} {r : LabelGraph.Row}
    (hr : r ∈ blockRows) (hk : RowKey dict r k) : (lamN dict k : ℤ) = r.weight := by
  classical
  have h : ∃ q ∈ blockRows, RowKey dict q k := ⟨r,hr,hk⟩
  rw [lamN, dif_pos h, rowKey_unique h.choose_spec.1 hr h.choose_spec.2 hk,
    Int.toNat_of_nonneg (rows_nonneg r hr)]

theorem lam_bound_of_cover {κ : Word → ℕ} (hC : CoversBlocks κ) (x : Word) (W : List Step)
    (hW : IsBlockWalk κ x W) : advance W ≤ lamN dict (key x W) := by
  obtain ⟨r, hr, hk, hw⟩ := hC hW
  have h := lamN_of_row hr hk
  omega

theorem block_arcs_of_cover {κ : Word → ℕ} (hC : CoversBlocks κ)
    (a b : Word) (S : Word → Prop) (hk : Keys κ (a, some b, S)) :
    ∃ e : Fin Zimin.Data.Full.arcs.length,
      weightedGraph.src e = vtx (.inn a) ∧ weightedGraph.dst e = vtx (.out b) ∧
      (∀ j ∈ weightedGraph.labels e, ∃ u, S u ∧ res u = j) ∧
      (lamN dict (a, some b, S) : ℤ) ≤ weightedGraph.weight e := by
  obtain ⟨x, W, hW, eq⟩ := hk
  obtain ⟨r, hr, rk, _⟩ := hC hW
  rw [eq] at rk
  obtain ⟨e, he⟩ := (arc_families r).2 (Or.inl hr)
  obtain ⟨hs, hlo, hhi, _⟩ := blockRows_shape r hr
  let i : Fin 3502 := ⟨r.src,hs⟩
  let j : Fin 3502 := ⟨r.dst - 3502,by omega⟩
  have ha : a = LabelDictionary.labelOf i := rk.1.trans (dict_lab_labelOf i)
  have hb : b = LabelDictionary.labelOf j := (Option.some.inj rk.2.1).trans (dict_lab_labelOf j)
  have hsrc : (weightedGraph.src e).val = r.src := congrArg LabelGraph.Row.src he
  have hdst : (weightedGraph.dst e).val = r.dst := congrArg LabelGraph.Row.dst he
  have hdst' : r.dst = 3502 + j.val := by change _ = 3502 + (r.dst - 3502); omega
  have resEq : (Zimin.Data.Full.arcs.get e).labels = r.labels := congrArg LabelGraph.Row.labels he
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact Fin.ext (hsrc.trans (vtx_numbers i).2.2.1.symm)
  · rw [hb]; exact Fin.ext (hdst.trans (hdst'.trans (vtx_numbers j).2.2.2.symm))
  · intro t ht
    have hm : t.val ∈ r.labels := resEq ▸ (Zimin.Bridge.mem_labels concreteShape e t).1 ht
    exact ⟨dict.lab t.val, (rk.2.2 _).2 ⟨t.val, hm, rfl⟩, by rw [dict_lab_labelOf, res_labelOf]⟩
  · exact le_of_eq ((lamN_of_row hr rk).trans (congrArg LabelGraph.Row.weight he).symm)

private theorem arc_of_cover {κ : Word → ℕ} (hC : CoversBlocks κ) (j : GArc) (hj : j.IsArc κ) :
    ∃ e : Fin Zimin.Data.Full.arcs.length,
      weightedGraph.src e = vtx j.src ∧ weightedGraph.dst e = vtx j.dst ∧
      (∀ t ∈ weightedGraph.labels e, ∃ u, j.labels u ∧ res u = t) ∧
      (j.wt (lamN dict) firstWeight lastWeight : ℤ) ≤ weightedGraph.weight e := by
  by_cases hn : NonBlock j
  · obtain ⟨e,hs,hd,hl,hw⟩ := concrete_nonblock_graph_arc (lamN dict) hj hn
    exact ⟨e,hs,hd,by simp [hl],le_of_eq hw.symm⟩
  · cases j with
    | block a b S => exact block_arcs_of_cover hC a b S hj
    | _ => exact (hn trivial).elim

/-- The homomorphism includes the actual endpoints, the resource injection and every family of arcs. -/
noncomputable def realizes_of_cover {κ : Word → ℕ} (hC : CoversBlocks κ) :
    Realizes κ (lamN dict) firstWeight lastWeight weightedGraph (vtx .start) (vtx .finish) := by
  classical
  let choose (j : GArc) := if h : j.IsArc κ then (arc_of_cover hC j h).choose else Zimin.Data.Full.first
  have good (j : GArc) (h : j.IsArc κ) : choose j = (arc_of_cover hC j h).choose := dif_pos h
  exact {
    vtx := vtx, vtx_start := rfl, vtx_finish := rfl,
    vtx_inj := fun _ _ hx hy h => LabelGraph.vtx_inj hx hy h,
    res := res, res_inj := fun _ _ hu hv h => LabelGraph.res_inj hu hv h,
    arc := choose,
    arc_src := fun j h => by rw [good j h]; exact (arc_of_cover hC j h).choose_spec.1,
    arc_dst := fun j h => by rw [good j h]; exact (arc_of_cover hC j h).choose_spec.2.1,
    arc_labels := fun j h => by rw [good j h]; exact (arc_of_cover hC j h).choose_spec.2.2.1,
    arc_weight := fun j h => by rw [good j h]; exact (arc_of_cover hC j h).choose_spec.2.2.2 }

/-- Existence of the concrete realization. -/
theorem realizes_exists {κ : Word → ℕ} (hC : CoversBlocks κ) :
    Nonempty (Realizes κ (lamN dict) firstWeight lastWeight weightedGraph (vtx .start) (vtx .finish)) :=
  ⟨realizes_of_cover hC⟩

/-- Every binary word without an instance of Z₄ has length at most `max 28 V`, from three premises: coverage of the
catalogue (`hC`), the capacities (`hκ`) and a bound `V` on the weights of the valid paths of the weighted graph
(`hV`). -/
theorem length_le_of_cover {κ : Word → ℕ} (hC : CoversBlocks κ)
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z)
    {V : ℤ} (hV : ∀ es, weightedGraph.Valid (vtx .start) (vtx .finish) es →
      (es.map weightedGraph.weight).sum ≤ V) :
    ∀ W : Word, Free 4 W → (W.length : ℤ) ≤ max 28 V :=
  length_le_of_realizes (realizes_of_cover hC) hκ (lam_bound_of_cover hC)
    first_bound last_bound hV (fun w hw => by
      by_contra h
      exact hw (Z3Tree.FullTree.unavoidable29 w (by omega)))

end Zimin.F42.BlockCatalogue
