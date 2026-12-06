import Zimin.F42.BlockCatalogue.Search
import Zimin.F42.BlockCatalogue.Agg

/-!
# BlockCatalogue: traces, cover and rows

`traceOf N W` lists the roles of `W` (`traceOf_length`), the rank of its exit label, the ranks of its labels and its
internal advance. `cover_of_checkOn`: if the kernel check `checkOn` of an entry `t` holds and the tables agree with `N`
on `A`, every block walk with entry label `lab t` has a row with its key (`RowKey`) and weight at least its advance,
compared in `ℤ`. `rowKey_block`: such a row has the endpoints and the label set of the block arc of the key in the
abstract graph `G` (`GArc`).
-/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

/-! ## Sets of ranks -/

theorem mem_insSet (a x : ℕ) : ∀ l : List ℕ, x ∈ insSet a l ↔ x = a ∨ x ∈ l
  | [] => by simp [insSet]
  | b :: l => by
    unfold insSet
    split
    · simp
    · split
      · next h => subst h; simp only [List.mem_cons]; constructor <;> intro h' <;> tauto
      · simp only [List.mem_cons, mem_insSet a x l]; tauto

theorem mem_nSet (x : ℕ) : ∀ l : List ℕ, x ∈ nSet l ↔ x ∈ l
  | [] => by simp [nSet]
  | a :: l => by
    show x ∈ insSet a (nSet l) ↔ x ∈ a :: l
    rw [mem_insSet, mem_nSet x l, List.mem_cons]

/-! ## Traces of walks -/

section traces
variable (N : Numbering) (W : List Step)

theorem traceOf_roles : (traceOf N W).1 = W.map Step.role := by
  simp [traceOf, nRec, encS, List.map_map, Function.comp_def]

/-- The length of a walk is the number of roles of its trace. -/
theorem traceOf_length : (traceOf N W).1.length = W.length := by rw [traceOf_roles, List.length_map]

theorem traceOf_exit : (traceOf N W).2.1 = ((exitLabel W).map N.rk).getD 0 := by
  simp [traceOf, nRec, exitLabel, List.getLast?_map, encS, Option.map_map, Function.comp_def]

theorem traceOf_labels : (traceOf N W).2.2.1 = nSet (W.map fun s => N.rk s.w) := by
  simp [traceOf, nRec, encS, List.map_map, Function.comp_def]

theorem traceOf_adv : (traceOf N W).2.2.2 = advance W := by
  simp only [traceOf, nRec, nAdv, advance, List.map_dropLast, List.map_map]
  congr 2
  refine List.map_congr_left fun s _ => ?_
  show ((encQ N s.sigma).head?.map fun e => e.1.2.2).getD 0 = Step.weight s
  cases h : s.sigma with
  | nil => simp [encS, encQ, Step.weight, h]
  | cons e q => simp [encS, encQ, encT, Step.weight, h]

end traces

/-! ## Cover -/

/-- The check of an entry and the statistics of its traces, from `checkFull`. -/
theorem checkFull_spec {A : List ℕ} {rt : ℕ → List (ℕ × List NTri)} {kt len : ℕ → ℕ} {t : ℕ} {rows : List Row}
    {st : ℕ × Bool × ℕ} (h : checkFull A rt kt len t rows st = true) :
    checkOn A rt kt len t rows = true ∧ (nTracesOn A rt kt len t).map traceStats = some st := by
  unfold checkFull at h
  unfold checkOn
  split at h
  · next trs heq =>
    rw [heq]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Option.map_some', Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h.1.1, h.1.2⟩, by rw [h.2]⟩
  · simp at h

/-- Cover: with the check of the entry `t` and the tables in agreement with `N` on `A`, every block walk with
entry label `lab t` has a row with its key and weight at least its advance, compared in `ℤ`. -/
theorem cover_of_checkOn (N : Numbering) {A : List ℕ} {rt : ℕ → List (ℕ × List NTri)} {kt len : ℕ → ℕ} {t : ℕ}
    {rows : List Row} (hA : ∀ i ∈ A, i < 3502) (hR : RetCompleteOn N A rt) (κ : Word → ℕ)
    (hκ : ∀ i ∈ A, κ (N.lab i) = kt i) (hlen : ∀ i ∈ A, (N.lab i).length = len i)
    (hc : checkOn A rt kt len t rows = true) {W : List Step} (h : IsBlockWalk κ (N.lab t) W) :
    ∃ r ∈ rows, RowKey N r (key (N.lab t) W) ∧ (advance W : ℤ) ≤ r.weight := by
  unfold checkOn at hc
  split at hc
  · next trs hs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    obtain ⟨hagg, hsrc⟩ := hc
    have htr := nTracesOn_complete N hA hR κ hκ hlen hs h
    obtain ⟨e, he, e1, e2, e3⟩ := nAgg_ge (List.mem_map_of_mem (f := fun x : Trace => x.2) htr)
    rw [hagg, List.mem_map] at he
    obtain ⟨r, hr, rfl⟩ := he
    refine ⟨r, hr, ⟨?_, ?_, fun u => ?_⟩, ?_⟩
    · show N.lab t = N.lab r.src
      rw [hsrc r hr]
    · cases hW : W.getLast? with
      | none =>
        have hne : W ≠ [] := by
          rintro rfl
          simp [IsBlockWalk] at h
        exact absurd (List.getLast?_eq_none_iff.mp hW) hne
      | some s =>
        have hmin : FactorMinimal3 s.w := (h.2.1 s (List.mem_of_getLast? hW)).1
        rw [traceOf_exit] at e1
        simp only [rowView, exitLabel, hW, Option.map_some', Option.getD_some] at e1
        show W.getLast?.map Step.w = some (N.lab (r.dst - 3502))
        rw [hW, e1, Option.map_some', N.lab_rk _ hmin]
    · show (∃ s ∈ W, s.w = u) ↔ ∃ i ∈ r.labels, N.lab i = u
      rw [traceOf_labels] at e2
      simp only [rowView] at e2
      rw [e2]
      constructor
      · rintro ⟨s, hs, rfl⟩
        exact ⟨N.rk s.w, (mem_nSet _ _).mpr (List.mem_map_of_mem hs), N.lab_rk _ (h.2.1 s hs).1⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ((mem_nSet _ _).mp hi)
        exact ⟨s, hs, (N.lab_rk _ (h.2.1 s hs).1).symm⟩
    · rw [traceOf_adv] at e3
      simpa [rowView] using e3
  · simp at hc

/-- The keys of the block walks from the entry `t` are carried by rows. -/
theorem keys_of_checkOn (N : Numbering) {A : List ℕ} {rt : ℕ → List (ℕ × List NTri)} {kt len : ℕ → ℕ} {t : ℕ}
    {rows : List Row} (hA : ∀ i ∈ A, i < 3502) (hR : RetCompleteOn N A rt) (κ : Word → ℕ)
    (hκ : ∀ i ∈ A, κ (N.lab i) = kt i) (hlen : ∀ i ∈ A, (N.lab i).length = len i)
    (hc : checkOn A rt kt len t rows = true) {b : Word} {S : Word → Prop} (hk : Keys κ (N.lab t, some b, S)) :
    ∃ r ∈ rows, RowKey N r (N.lab t, some b, S) := by
  obtain ⟨x, W, hW, hkey⟩ := hk
  have hx : x = N.lab t := congrArg Prod.fst hkey
  subst hx
  obtain ⟨r, hr, hrk, -⟩ := cover_of_checkOn N hA hR κ hκ hlen hc hW
  exact ⟨r, hr, hkey ▸ hrk⟩

/-- A row with the key `(a, b, S)` has the endpoints and the label set of the block arc of the key. -/
theorem rowKey_block (N : Numbering) {r : Row} {a b : Word} {S : Word → Prop} (h : RowKey N r (a, some b, S)) :
    (GArc.block a b S).src = .inn (N.lab r.src) ∧ (GArc.block a b S).dst = .out (N.lab (r.dst - 3502)) ∧
      ∀ u, (GArc.block a b S).labels u ↔ ∃ i ∈ r.labels, N.lab i = u := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  refine ⟨by rw [GArc.src, h1], by rw [GArc.dst, Option.some.inj h2], fun u => h3 u⟩

end Zimin.F42.BlockCatalogue
