import Zimin.F42.BlockWalks.Queues

/-!
# The pending-loop automaton and block walks (paper, Definitions 4.11–4.13, Lemma 4.15)

A flagged triple is `(t, φ)`; `t.1`, `t.2.1`, `t.2.2` are the source, the target and the advance of `t`. A block walk
`Arr₁ → Dep₁ → ⋯ → Arrₙ → Depₙ` is a list of `n` steps; step `i` records the arrival state `Arr(w_i; ρ_i; f_i)`, the
role taken and the departure state `Dep(w_i; σ_i)`.

The automaton uses the capacity `κ` only through (R4), (W2) and (W4); here it is a parameter `κ : Word → ℕ`. The
paper's automaton is the one for `κ` the capacity of Definition 3.10. A larger `κ` only admits more walks.
-/

namespace Zimin.F42.BlockWalks
open Words

/-! ## Definition 4.11 -/

/-- A queue: flagged transition triples, the target of each the source of the next. -/
def IsQueue (q : Queue) : Prop :=
  (∀ e ∈ q, IsTriple e.1.1 e.1.2.1 e.1.2.2) ∧ ∀ i (hi : i + 1 < q.length), q[i].1.2.1 = q[i + 1].1.1

/-- A queue that is empty or has source `z`. -/
def QueueAt (z : Word) (q : Queue) : Prop := IsQueue q ∧ ∀ e ∈ q.head?, e.1.1 = z

/-- Two queues agree: their triples coincide on the first `min(|q|, |q'|)` positions. -/
def Agree (q q' : Queue) : Prop :=
  (q.map Prod.fst).take (min q.length q'.length) = (q'.map Prod.fst).take (min q.length q'.length)

/-- The merge `q ⊔ q'`: position by position, the triple of `q` (of `q'` beyond `q`) and the larger flag
(`merge_length`, `merge_triples`, `merge_flag`). -/
def merge : Queue → Queue → Queue
  | (t, f) :: q, (_, f') :: q' => (t, f || f') :: merge q q'
  | [], q' => q'
  | q, [] => q

/-- `Loop(z, d)` with flag `1` on its last triple and `0` on the others: `L̄oop(z, d)` for `IsLoop z d T`. -/
def flagLast (T : List Tri) : Queue := T.dropLast.map (fun t => (t, false)) ++ T.getLast?.toList.map (fun t => (t, true))

/-! ## Definition 4.12 -/

/-- The roles at an arrival state: final, or open with a distance `d`. -/
inductive Role
  | final
  | opn (d : ℕ)
  deriving DecidableEq

def Role.isOpen : Role → Bool
  | .final => false
  | .opn _ => true

/-- The distance of an open role (`0` for the final role). -/
def Role.dist : Role → ℕ
  | .final => 0
  | .opn d => d

/-- A role `Arr(z; ρ; f) → Dep(z; σ)` is allowed. Final role: no triple of `ρ` leads to `z`, and `σ = ρ`. Open role with
distance `d ∈ Ret(z)`: (R1) no triple of `ρ` with flag `1` leads to `z`; (R2) `ρ` and `L̄oop(z, d)` agree; (R3) the
first triple of `ρ` leading to `z`, if any, is at position `|Loop(z, d)|` (index `|Loop(z, d)| - 1`); (R4) `f = 1` and
`κ(z) = 2` do not both hold; and `σ = ρ ⊔ L̄oop(z, d)`. -/
def RoleOK (κ : Word → ℕ) (z : Word) (ρ : Queue) (f : Bool) : Role → Queue → Prop
  | .final, σ => (∀ e ∈ ρ, e.1.2.1 ≠ z) ∧ σ = ρ
  | .opn d, σ => Ret z d ∧ ∃ T, IsLoop z d T ∧
      (∀ e ∈ ρ, e.2 = true → e.1.2.1 ≠ z) ∧
      Agree ρ (flagLast T) ∧
      (∀ i (hi : i < ρ.length), ρ[i].1.2.1 = z → (∀ j (hj : j < i), ρ[j].1.2.1 ≠ z) → i + 1 = T.length) ∧
      ¬ (f = true ∧ κ z = 2) ∧
      σ = merge ρ (flagLast T)

/-- The forced transition `Dep(z; σ) → Arr(y; σ'; φ)` of weight `λ`: the first element of `σ` is `((z, y, λ), φ)` and
its remainder is `σ'`. -/
def Forced (z : Word) (σ : Queue) (y : Word) (σ' : Queue) (φ : Bool) (lam : ℕ) : Prop := σ = ((z, y, lam), φ) :: σ'

/-! ## Definition 4.13 -/

/-- A step of a walk: the arrival state `Arr(w; ρ; f)`, the role, and the departure state `Dep(w; σ)`. -/
@[ext] structure Step where
  w : Word
  rho : Queue
  f : Bool
  role : Role
  sigma : Queue

/-- The steps with arrival label `u`. -/
def arrivals (W : List Step) (u : Word) : List Step := W.filter fun s => s.w = u

/-- (W1): the first index with a given label has flag `0`, every later one has flag `1`. -/
def W1 (W : List Step) : Prop := ∀ i (hi : i < W.length), W[i].f = true ↔ ∃ j < i, W[j]?.map Step.w = some W[i].w

/-- (W2): at most `κ(u)` indices have label `u`. -/
def W2 (κ : Word → ℕ) (W : List Step) : Prop := ∀ u, (arrivals W u).length ≤ κ u

/-- (W3): at most one index with label `u` has the final role. -/
def W3 (W : List Step) : Prop := ∀ u, ((arrivals W u).filter fun s => s.role = .final).length ≤ 1

/-- (W4): at most `κ(u) - 1` indices with label `u` have an open role. -/
def W4 (κ : Word → ℕ) (W : List Step) : Prop := ∀ u, ((arrivals W u).filter fun s => s.role.isOpen).length ≤ κ u - 1

/-- (W5): the distances of the open roles at label `u` sum to at most `|u|`. -/
def W5 (W : List Step) : Prop := ∀ u, ((arrivals W u).map fun s => s.role.dist).sum ≤ u.length

/-- (W1)–(W5). -/
def WConds (κ : Word → ℕ) (W : List Step) : Prop := W1 W ∧ W2 κ W ∧ W3 W ∧ W4 κ W ∧ W5 W

/-- Definition 4.13: `W` is a block walk with entry label `x`. It starts at `Arr(x; (); 0)`; all its states are states
(the label is in `𝒵`, the queues are empty or have that source); every role is allowed; consecutive steps are joined by
forced transitions; the last departure state is terminal (earlier ones are not, as forced transitions leave them); and
(W1)–(W5) hold. -/
def IsBlockWalk (κ : Word → ℕ) (x : Word) (W : List Step) : Prop :=
  W.head?.map (fun s => (s.w, s.rho, s.f)) = some (x, [], false) ∧
  (∀ s ∈ W, FactorMinimal3 s.w ∧ QueueAt s.w s.rho ∧ QueueAt s.w s.sigma ∧ RoleOK κ s.w s.rho s.f s.role s.sigma) ∧
  (∀ i (hi : i + 1 < W.length), ∃ lam, Forced W[i].w W[i].sigma W[i + 1].w W[i + 1].rho W[i + 1].f lam) ∧
  W.getLast?.map Step.sigma = some [] ∧
  WConds κ W

/-- The weight of the forced transition leaving a departure state. -/
def Step.weight (s : Step) : ℕ := (s.sigma.head?.map fun e => e.1.2.2).getD 0

/-- The internal advance: the sum of the weights of the `n - 1` forced transitions. -/
def advance (W : List Step) : ℕ := (W.dropLast.map Step.weight).sum

/-- The exit label `w_n`. -/
def exitLabel (W : List Step) : Option Word := W.getLast?.map Step.w

/-- The label set `{w_1, …, w_n}`. -/
def labelSet (W : List Step) (u : Word) : Prop := ∃ s ∈ W, s.w = u

/-- The key `(x, w_n, {w_1, …, w_n})` of a walk with entry label `x`. -/
def key (x : Word) (W : List Step) : Word × Option Word × (Word → Prop) := (x, exitLabel W, labelSet W)

/-! ## Transitions -/

/-- A non-terminal departure state has an outgoing forced transition (and only one, `forced_det`). -/
theorem forced_exists {z : Word} {σ : Queue} (h : QueueAt z σ) (hne : σ ≠ []) :
    ∃ y σ' φ lam, Forced z σ y σ' φ lam := by
  obtain ⟨⟨⟨y0, y, lam⟩, φ⟩, σ', rfl⟩ := List.exists_cons_of_ne_nil hne
  have h0 : y0 = z := h.2 _ rfl
  subst h0
  exact ⟨y, σ', φ, lam, rfl⟩

/-- In a block walk only the last departure state is terminal. -/
theorem walk_nonterminal {κ : Word → ℕ} {x : Word} {W : List Step} (h : IsBlockWalk κ x W) :
    ∀ i (hi : i + 1 < W.length), W[i].sigma ≠ [] := by
  intro i hi
  obtain ⟨lam, hf⟩ := h.2.2.1 i hi
  unfold Forced at hf; rw [hf]; simp

/-! ## Merges and flagged loops -/

theorem merge_nil_right (q : Queue) : merge q [] = q := by cases q <;> rfl

theorem merge_length : ∀ q q' : Queue, (merge q q').length = max q.length q'.length
  | (t, f) :: q, (_, f') :: q' => by simp only [merge, List.length_cons, merge_length q q']; omega
  | [], q' => by simp [merge]
  | _ :: _, [] => by simp [merge]

theorem agree_cons {a b : Tri × Bool} {q q' : Queue} : Agree (a :: q) (b :: q') ↔ a.1 = b.1 ∧ Agree q q' := by
  simp only [Agree, List.map_cons, List.length_cons, Nat.add_min_add_right, List.take_succ_cons, List.cons.injEq]

/-- The merge of two agreeing queues has the triples of the longer one. -/
theorem merge_triples : ∀ {q q' : Queue}, Agree q q' →
    (merge q q').map Prod.fst = if q.length ≤ q'.length then q'.map Prod.fst else q.map Prod.fst
  | (t, f) :: q, (t', f') :: q', h => by
    obtain ⟨h1, h2⟩ := agree_cons.mp h
    simp only at h1; subst h1
    simp only [merge, List.map_cons, merge_triples h2, List.length_cons, Nat.add_le_add_iff_right]
    split <;> rfl
  | [], q', _ => by simp [merge]
  | _ :: _, [], _ => by simp [merge]

/-- The flag of the merge at a position is the larger of the flags of the two queues there (an absent flag counts as
`0`). -/
theorem merge_flag : ∀ (q q' : Queue) (i : ℕ) (hi : i < (merge q q').length),
    (merge q q')[i].2 = (q[i]?.any Prod.snd || q'[i]?.any Prod.snd)
  | (t, f) :: q, (_, f') :: q', 0, _ => rfl
  | (t, f) :: q, (_, f') :: q', i + 1, hi => by
    simp only [merge, List.getElem_cons_succ, List.getElem?_cons_succ]
    exact merge_flag q q' i (by simpa [merge] using hi)
  | [], q', i, hi => by
    simp only [merge] at hi ⊢
    rw [List.getElem?_eq_getElem hi]; simp
  | e :: q, [], i, hi => by
    have hi' : i < (e :: q).length := by simpa [merge_nil_right] using hi
    simp only [merge_nil_right]
    rw [List.getElem?_eq_getElem hi']; simp

theorem flagLast_triples (T : List Tri) : (flagLast T).map Prod.fst = T := by
  rcases List.eq_nil_or_concat T with rfl | ⟨T', a, rfl⟩
  · rfl
  · simp [flagLast, List.concat_eq_append, Function.comp_def]

/-- `L̄oop` has flag `1` exactly at its last position. -/
theorem flagLast_flag (T : List Tri) (i : ℕ) (hi : i < (flagLast T).length) : (flagLast T)[i].2 = decide (i + 1 = T.length) := by
  rcases List.eq_nil_or_concat T with rfl | ⟨T', a, rfl⟩
  · simp [flagLast] at hi
  · simp only [List.concat_eq_append, flagLast, List.dropLast_concat, List.getLast?_concat, Option.toList_some,
      List.map_cons, List.map_nil, List.length_append, List.length_map, List.length_singleton] at hi ⊢
    by_cases h : i < T'.length
    · rw [List.getElem_append_left (by simpa using h)]; simp; omega
    · rw [List.getElem_append_right (by simp; omega)]; simp; omega

/-! ## Lemma 4.15 -/

theorem length_filter_split {α : Type} (p : α → Bool) :
    ∀ l : List α, l.length = (l.filter p).length + (l.filter fun a => !p a).length
  | [] => rfl
  | a :: l => by cases h : p a <;> simp [List.filter_cons, h, length_filter_split p l] <;> omega

theorem length_le_sum_filter {α β : Type} [DecidableEq β] (g : α → β) :
    ∀ (U : List β) (l : List α), U.Nodup → (∀ a ∈ l, g a ∈ U) →
      l.length ≤ (U.map fun u => (l.filter fun a => g a = u).length).sum
  | [], l, _, h => by
    cases l with
    | nil => simp
    | cons a _ => exact absurd (h a (List.mem_cons_self ..)) (by simp)
  | u :: U, l, hU, h => by
    rw [List.nodup_cons] at hU
    have hrest : ∀ a ∈ l.filter (fun a => !decide (g a = u)), g a ∈ U := by
      intro a ha
      rw [List.mem_filter] at ha
      rcases List.mem_cons.mp (h a ha.1) with h1 | h1
      · simp [h1] at ha
      · exact h1
    have ih := length_le_sum_filter g U _ hU.2 hrest
    have hcongr : (U.map fun u' => ((l.filter fun a => !decide (g a = u)).filter fun a => g a = u').length) =
        (U.map fun u' => (l.filter fun a => g a = u').length) := by
      apply List.map_congr_left
      intro u' hu'
      rw [List.filter_filter]
      congr 2; funext a
      have hne : u' ≠ u := fun h' => hU.1 (h' ▸ hu')
      by_cases hau : g a = u'
      · simp [hau, hne]
      · simp [hau]
    rw [hcongr] at ih
    rw [length_filter_split (fun a => decide (g a = u)) l, List.map_cons, List.sum_cons]
    omega

theorem sum_map_le {α : Type} {f g : α → ℕ} : ∀ (U : List α), (∀ u ∈ U, f u ≤ g u) → (U.map f).sum ≤ (U.map g).sum
  | [], _ => le_rfl
  | u :: U, h => by
    simp only [List.map_cons, List.sum_cons]
    have := h u (List.mem_cons_self ..)
    have := sum_map_le U (fun v hv => h v (List.mem_cons_of_mem _ hv))
    omega

/-- Lemma 4.15, the bound: a block walk whose labels lie in a list `Zs` of distinct labels has length at most
`∑_{u ∈ Zs} κ(u)`. (With `Zs = 𝒵`, the 3502 labels, and `κ` the capacity, the bound is `7032` by Finite fact 3.14.) -/
theorem walk_length_le {κ : Word → ℕ} {x : Word} {W : List Step} (h : IsBlockWalk κ x W) (Zs : List Word)
    (hZ : Zs.Nodup) (hW : ∀ s ∈ W, s.w ∈ Zs) : W.length ≤ (Zs.map κ).sum :=
  (length_le_sum_filter Step.w Zs W hZ hW).trans (sum_map_le Zs fun u _ => h.2.2.2.2.2.1 u)

theorem sum_append_nat (l l' : List ℕ) : (l ++ l').sum = l.sum + l'.sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, List.sum_cons, ih]; omega

/-- Lemma 4.15, the search: each of (W1)–(W5), once violated by an initial part of a sequence of steps, is violated by
every extension of it; so a search that abandons violating partial walks loses no block walk. -/
theorem wconds_append {κ : Word → ℕ} {W W' : List Step} (h : WConds κ (W ++ W')) : WConds κ W := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have harr : ∀ u, arrivals (W ++ W') u = arrivals W u ++ arrivals W' u := fun u => List.filter_append ..
  refine ⟨fun i hi => ?_, fun u => ?_, fun u => ?_, fun u => ?_, fun u => ?_⟩
  · have := h1 i (by simp; omega)
    rw [List.getElem_append_left hi] at this
    rw [this]
    constructor
    · rintro ⟨j, hj, hj'⟩; exact ⟨j, hj, by rwa [List.getElem?_append_left (by omega)] at hj'⟩
    · rintro ⟨j, hj, hj'⟩; exact ⟨j, hj, by rwa [List.getElem?_append_left (by omega)]⟩
  · have := h2 u; rw [harr, List.length_append] at this; omega
  · have := h3 u; rw [harr, List.filter_append, List.length_append] at this; omega
  · have := h4 u; rw [harr, List.filter_append, List.length_append] at this; omega
  · have := h5 u; rw [harr, List.map_append, sum_append_nat] at this; omega

theorem ret_bounds {z : Word} {d : ℕ} (h : Ret z d) : 1 ≤ d ∧ d ≤ z.length := by
  obtain ⟨T, ⟨hz, hd, -⟩, -⟩ := h
  exact dist_bounds hz hd

/-- Lemma 4.15, the choices: a role is final or open with a distance `d ∈ Ret(z)`, and `Ret(z) ⊆ [1, |z|]`; so an
arrival state has at most `1 + |Ret(z)|` roles. -/
theorem roleOK_cases {κ : Word → ℕ} {z : Word} {ρ σ : Queue} {f : Bool} {r : Role} (h : RoleOK κ z ρ f r σ) :
    r = .final ∨ ∃ d, r = .opn d ∧ Ret z d ∧ 1 ≤ d ∧ d ≤ z.length := by
  cases r with
  | final => exact Or.inl rfl
  | opn d => exact Or.inr ⟨d, rfl, h.1, ret_bounds h.1⟩

/-- A role determines the departure state. -/
theorem roleOK_det {κ : Word → ℕ} {z : Word} {ρ σ σ' : Queue} {f : Bool} {r : Role} (h : RoleOK κ z ρ f r σ)
    (h' : RoleOK κ z ρ f r σ') : σ = σ' := by
  cases r with
  | final => exact h.2.trans h'.2.symm
  | opn d =>
    obtain ⟨-, T, hT, -, -, -, -, rfl⟩ := h
    obtain ⟨-, T', hT', -, -, -, -, rfl⟩ := h'
    rw [(loop_exists_unique hT.1 hT.2.1).unique hT hT']

/-- A departure state has at most one outgoing transition. -/
theorem forced_det {z y y' : Word} {σ σ₁ σ₂ : Queue} {φ φ' : Bool} {lam lam' : ℕ} (h : Forced z σ y σ₁ φ lam)
    (h' : Forced z σ y' σ₂ φ' lam') : y = y' ∧ σ₁ = σ₂ ∧ φ = φ' ∧ lam = lam' := by
  unfold Forced at h h'
  rw [h] at h'
  simp only [List.cons.injEq, Prod.mk.injEq, true_and] at h'
  exact ⟨h'.1.1.1, h'.2, h'.1.2, h'.1.1.2⟩

theorem getElem_of_map_eq {α β : Type} {f : α → β} {l l' : List α} (h : l.map f = l'.map f) (i : ℕ) (hi : i < l.length)
    (hi' : i < l'.length) : f l[i] = f l'[i] := by
  have := congrArg (fun m => m[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi', Option.map_some'] at this
  exact Option.some.inj this

/-! ## Lemma 4.15: the search -/

/-- The conditions on one step: its states are states and its role is allowed (as in `IsBlockWalk`). -/
def StepOK (κ : Word → ℕ) (s : Step) : Prop :=
  FactorMinimal3 s.w ∧ QueueAt s.w s.rho ∧ QueueAt s.w s.sigma ∧ RoleOK κ s.w s.rho s.f s.role s.sigma

/-- A partial walk: all conditions of a block walk except that the last departure state be terminal. -/
def PartialWalk (κ : Word → ℕ) (x : Word) (W : List Step) : Prop :=
  W.head?.map (fun s => (s.w, s.rho, s.f)) = some (x, [], false) ∧ (∀ s ∈ W, StepOK κ s) ∧
  (∀ i (hi : i + 1 < W.length), ∃ lam, Forced W[i].w W[i].sigma W[i + 1].w W[i + 1].rho W[i + 1].f lam) ∧
  WConds κ W

theorem isBlockWalk_iff {κ : Word → ℕ} {x : Word} {W : List Step} :
    IsBlockWalk κ x W ↔ PartialWalk κ x W ∧ W.getLast?.map Step.sigma = some [] :=
  ⟨fun h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩, h.2.2.2.1⟩, fun ⟨h, ht⟩ => ⟨h.1, h.2.1, h.2.2.1, ht, h.2.2.2⟩⟩

/-- A partial walk is determined by its entry label and its roles. -/
theorem partial_determined {κ : Word → ℕ} {x : Word} {W W' : List Step} (h : PartialWalk κ x W)
    (h' : PartialWalk κ x W') (hr : W.map Step.role = W'.map Step.role) : W = W' := by
  have hlen : W.length = W'.length := by simpa using congrArg List.length hr
  have key : ∀ i (hi : i < W.length) (hi' : i < W'.length), W[i] = W'[i] := by
    intro i
    induction i with
    | zero =>
      intro hi hi'
      have e1 := h.1; have e2 := h'.1
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi, Option.map_some'] at e1
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi', Option.map_some'] at e2
      simp only [Option.some.injEq, Prod.mk.injEq] at e1 e2
      have hrole := getElem_of_map_eq hr 0 hi hi'
      have hs := (h.2.1 _ (List.getElem_mem hi)).2.2.2
      have hs' := (h'.2.1 _ (List.getElem_mem hi')).2.2.2
      rw [e1.1, e1.2.1, e1.2.2, hrole] at hs
      rw [e2.1, e2.2.1, e2.2.2] at hs'
      have hsig := roleOK_det hs hs'
      ext <;> simp_all
    | succ i ih =>
      intro hi hi'
      have heq := ih (by omega) (by omega)
      obtain ⟨lam, hf⟩ := h.2.2.1 i hi
      obtain ⟨lam', hf'⟩ := h'.2.2.1 i hi'
      rw [← heq] at hf'
      obtain ⟨e1, e2, e3, -⟩ := forced_det hf hf'
      have hrole := getElem_of_map_eq hr (i + 1) hi hi'
      have hs := (h.2.1 _ (List.getElem_mem hi)).2.2.2
      have hs' := (h'.2.1 _ (List.getElem_mem hi')).2.2.2
      rw [e1, e2, e3, hrole] at hs
      have hsig := roleOK_det hs hs'
      ext <;> simp_all
  exact List.ext_getElem hlen key

/-- A block walk is determined by its entry label and its roles. -/
theorem walk_determined {κ : Word → ℕ} {x : Word} {W W' : List Step} (h : IsBlockWalk κ x W)
    (h' : IsBlockWalk κ x W') (hr : W.map Step.role = W'.map Step.role) : W = W' :=
  partial_determined (isBlockWalk_iff.mp h).1 (isBlockWalk_iff.mp h').1 hr

/-- All lists of length at most `n` with entries in `A`. -/
def listsUpTo {α : Type} (A : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: A.flatMap fun a => (listsUpTo A n).map (a :: ·)

theorem mem_listsUpTo {α : Type} (A : List α) : ∀ (n : ℕ) (l : List α), l.length ≤ n → (∀ a ∈ l, a ∈ A) →
    l ∈ listsUpTo A n
  | 0, [], _, _ => List.mem_singleton_self _
  | 0, _ :: _, hl, _ => by simp at hl
  | n + 1, [], _, _ => List.mem_cons_self ..
  | n + 1, a :: l, hl, hA => by
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a, hA a (List.mem_cons_self ..), ?_⟩)
    exact List.mem_map.mpr ⟨l, mem_listsUpTo A n l (by simpa using hl) (fun b hb => hA b (List.mem_cons_of_mem _ hb)),
      rfl⟩

theorem le_foldr_max {l : List ℕ} {a : ℕ} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp only [List.foldr_cons]; omega
    · have := ih h; simp only [List.foldr_cons]; omega

/-- The nodes kept by the search of Lemma 4.15 from `Arr(x; (); 0)`. A first step: an allowed role at `Arr(x; (); 0)`. A
further step: from the last departure state, the forced transition and an allowed role. A node is kept only if its
steps satisfy (W1)–(W5). -/
inductive Kept (κ : Word → ℕ) (x : Word) : List Step → Prop
  | start {s : Step} : s.w = x → s.rho = [] → s.f = false → StepOK κ s → WConds κ [s] → Kept κ x [s]
  | next {P : List Step} {s s' : Step} {lam : ℕ} : Kept κ x P → P.getLast? = some s →
      Forced s.w s.sigma s'.w s'.rho s'.f lam → StepOK κ s' → WConds κ (P ++ [s']) → Kept κ x (P ++ [s'])

/-- The walks recorded by the search: kept nodes whose last departure state is terminal. -/
def Recorded (κ : Word → ℕ) (x : Word) (W : List Step) : Prop := Kept κ x W ∧ W.getLast?.map Step.sigma = some []

theorem head?_append_ne {α : Type} {P Q : List α} (h : P ≠ []) : (P ++ Q).head? = P.head? := by
  obtain ⟨a, P', rfl⟩ := List.exists_cons_of_ne_nil h; rfl

theorem getLast?_some {α : Type} {P : List α} {s : α} (h : P.getLast? = some s) :
    ∃ hn : 0 < P.length, P[P.length - 1] = s := by
  rw [List.getLast?_eq_getElem?] at h
  obtain ⟨hn, e⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨by omega, e⟩

/-- An initial part of a partial walk is a partial walk. -/
theorem partial_append {κ : Word → ℕ} {x : Word} {P Q : List Step} (h : PartialWalk κ x (P ++ Q)) (hP : P ≠ []) :
    PartialWalk κ x P := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, fun s hs => h2 s (List.mem_append_left _ hs), fun i hi => ?_, wconds_append h4⟩
  · rwa [head?_append_ne hP] at h1
  · obtain ⟨lam, hf⟩ := h3 i (by simp; omega)
    rw [List.getElem_append_left (show i < P.length by omega), List.getElem_append_left hi] at hf
    exact ⟨lam, hf⟩

/-- The forced transition from the last step of `P` to `s'`, read in `P ++ [s']`. -/
theorem forced_snoc {P : List Step} {s s' : Step} (hlast : P.getLast? = some s) (i : ℕ) (hi : i + 1 = P.length)
    (hi' : i + 1 < (P ++ [s']).length) (lam : ℕ) :
    Forced (P ++ [s'])[i].w (P ++ [s'])[i].sigma (P ++ [s'])[i + 1].w (P ++ [s'])[i + 1].rho (P ++ [s'])[i + 1].f lam ↔
      Forced s.w s.sigma s'.w s'.rho s'.f lam := by
  obtain ⟨hn, hPs⟩ := getLast?_some hlast
  obtain rfl : i = P.length - 1 := by omega
  rw [List.getElem_append_left (show P.length - 1 < P.length by omega), List.getElem_concat_length hi, hPs]

theorem Kept.partial {κ : Word → ℕ} {x : Word} {P : List Step} (h : Kept κ x P) : PartialWalk κ x P := by
  induction h with
  | start h1 h2 h3 hs hw => exact ⟨by simp [h1, h2, h3], by simpa using hs, fun i hi => by simp at hi, hw⟩
  | @next P s s' lam hP hlast hf hs hw ih =>
    obtain ⟨i1, i2, i3, -⟩ := ih
    obtain ⟨hn, -⟩ := getLast?_some hlast
    have hne : P ≠ [] := List.ne_nil_of_length_pos hn
    refine ⟨by rwa [head?_append_ne hne], fun t ht => ?_, fun i hi => ?_, hw⟩
    · rcases List.mem_append.mp ht with ht | ht
      · exact i2 t ht
      · rw [List.mem_singleton.mp ht]; exact hs
    · by_cases hiP : i + 1 < P.length
      · obtain ⟨lam', hf'⟩ := i3 i hiP
        rw [List.getElem_append_left (show i < P.length by omega), List.getElem_append_left hiP]
        exact ⟨lam', hf'⟩
      · exact ⟨lam, (forced_snoc hlast i (by simp at hi; omega) hi lam).mpr hf⟩

theorem Kept.of_partial {κ : Word → ℕ} {x : Word} :
    ∀ (n : ℕ) (P : List Step), P.length = n + 1 → PartialWalk κ x P → Kept κ x P := by
  intro n
  induction n with
  | zero =>
    intro P hl h
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨h1, h2, -, h4⟩ := h
    simp only [List.head?_cons, Option.map_some', Option.some.injEq, Prod.mk.injEq] at h1
    exact .start h1.1 h1.2.1 h1.2.2 (h2 s (List.mem_singleton_self _)) h4
  | succ n ih =>
    intro P hl h
    rcases List.eq_nil_or_concat P with rfl | ⟨P0, s', rfl⟩
    · simp at hl
    · rw [List.concat_eq_append] at h hl ⊢
      have hl0 : P0.length = n + 1 := by simp at hl; omega
      have hne : P0 ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hk := ih P0 hl0 (partial_append h hne)
      obtain ⟨-, h2, h3, h4⟩ := h
      have hlast : P0.getLast? = some P0[P0.length - 1] := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      obtain ⟨lam, hf⟩ := h3 (P0.length - 1) (by simp; omega)
      exact .next hk hlast ((forced_snoc hlast _ (by omega) _ lam).mp hf) (h2 s' (by simp)) h4

/-- The kept nodes are exactly the partial walks. -/
theorem kept_iff {κ : Word → ℕ} {x : Word} {P : List Step} : Kept κ x P ↔ PartialWalk κ x P := by
  refine ⟨Kept.partial, fun h => ?_⟩
  have hne : P ≠ [] := by rintro rfl; cases h.1
  exact Kept.of_partial (P.length - 1) P (by have := List.length_pos_of_ne_nil hne; omega) h

/-- Lemma 4.15: the roots of the search are the allowed first steps at `Arr(x; (); 0)` satisfying (W1)–(W5). -/
theorem kept_single_iff {κ : Word → ℕ} {x : Word} {s : Step} :
    Kept κ x [s] ↔ s.w = x ∧ s.rho = [] ∧ s.f = false ∧ StepOK κ s ∧ WConds κ [s] := by
  constructor
  · intro h
    obtain ⟨h1, h2, -, h4⟩ := kept_iff.mp h
    simp only [List.head?_cons, Option.map_some', Option.some.injEq, Prod.mk.injEq] at h1
    exact ⟨h1.1, h1.2.1, h1.2.2, h2 s (List.mem_singleton_self _), h4⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact .start h1 h2 h3 h4 h5

/-- Lemma 4.15: the children of a kept node `P` with last step `s` are the `P ++ [s']` where `s'` follows the forced
transition from `Dep(s)` and an allowed role, and the steps satisfy (W1)–(W5). -/
theorem kept_snoc_iff {κ : Word → ℕ} {x : Word} {P : List Step} {s s' : Step} (hP : Kept κ x P)
    (hlast : P.getLast? = some s) :
    Kept κ x (P ++ [s']) ↔ (∃ lam, Forced s.w s.sigma s'.w s'.rho s'.f lam) ∧ StepOK κ s' ∧ WConds κ (P ++ [s']) := by
  constructor
  · intro h
    obtain ⟨-, h2, h3, h4⟩ := kept_iff.mp h
    obtain ⟨hn, -⟩ := getLast?_some hlast
    obtain ⟨lam, hf⟩ := h3 (P.length - 1) (by simp; omega)
    exact ⟨⟨lam, (forced_snoc hlast _ (by omega) _ lam).mp hf⟩, h2 s' (by simp), h4⟩
  · rintro ⟨⟨lam, hf⟩, hs, hw⟩; exact .next hP hlast hf hs hw

/-- Lemma 4.15: the parent of a kept node is kept. -/
theorem kept_parent {κ : Word → ℕ} {x : Word} {P Q : List Step} (h : Kept κ x (P ++ Q)) (hP : P ≠ []) : Kept κ x P :=
  kept_iff.mpr (partial_append (kept_iff.mp h) hP)

/-- Lemma 4.15: the search records exactly the block walks. -/
theorem recorded_iff {κ : Word → ℕ} {x : Word} {W : List Step} : Recorded κ x W ↔ IsBlockWalk κ x W := by
  rw [Recorded, kept_iff, isBlockWalk_iff]

/-- Lemma 4.15: every block walk is reached through its own initial parts, all of them kept. -/
theorem walk_prefix_kept {κ : Word → ℕ} {x : Word} {W : List Step} (h : IsBlockWalk κ x W) :
    ∀ n, 0 < n → n ≤ W.length → Kept κ x (W.take n) := by
  intro n hn hnW
  have hW := (isBlockWalk_iff.mp h).1
  rw [← List.take_append_drop n W] at hW
  exact kept_iff.mpr (partial_append hW (List.ne_nil_of_length_pos (by simp; omega)))

/-- Lemma 4.15, depth: every kept node — finished or not — whose labels lie in a list `Zs` of distinct words has at
most `∑_{u ∈ Zs} κ(u)` steps, by (W2). -/
theorem kept_length_le {κ : Word → ℕ} {x : Word} {P : List Step} (h : Kept κ x P) (Zs : List Word) (hZ : Zs.Nodup)
    (hP : ∀ s ∈ P, s.w ∈ Zs) : P.length ≤ (Zs.map κ).sum :=
  (length_le_sum_filter Step.w Zs P hZ hP).trans (sum_map_le Zs fun u _ => (kept_iff.mp h).2.2.2.2.1 u)

/-- Lemma 4.15, branching: a kept node is determined by its entry label and its roles. -/
theorem kept_determined {κ : Word → ℕ} {x : Word} {P P' : List Step} (h : Kept κ x P) (h' : Kept κ x P')
    (hr : P.map Step.role = P'.map Step.role) : P = P' :=
  partial_determined (kept_iff.mp h) (kept_iff.mp h') hr

/-- Lemma 4.15, the search tree is finite: if all labels lie in a list `Zs` of distinct words, then the role sequences
of all kept nodes lie in one finite list; with `kept_determined`, there are finitely many kept nodes. -/
theorem kept_finite (κ : Word → ℕ) (x : Word) (Zs : List Word) (hZ : Zs.Nodup) (hall : ∀ u, FactorMinimal3 u → u ∈ Zs) :
    ∃ R : List (List Role), ∀ P, Kept κ x P → P.map Step.role ∈ R := by
  let M := (Zs.map List.length).foldr max 0
  refine ⟨listsUpTo (.final :: (List.range' 1 M).map Role.opn) (Zs.map κ).sum, fun P hP => ?_⟩
  have hsteps := (kept_iff.mp hP).2.1
  have hmem : ∀ s ∈ P, s.w ∈ Zs := fun s hs => hall _ (hsteps s hs).1
  apply mem_listsUpTo
  · rw [List.length_map]; exact kept_length_le hP Zs hZ hmem
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    rcases roleOK_cases (hsteps s hs).2.2.2 with h | ⟨d, h, -, hd1, hd2⟩
    · rw [h]; exact List.mem_cons_self ..
    · rw [h]
      have : s.w.length ≤ M := le_foldr_max (List.mem_map.mpr ⟨s.w, hmem s hs, rfl⟩)
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨d, List.mem_range'_1.mpr ⟨hd1, by omega⟩, rfl⟩)

/-- Lemma 4.15, finiteness: if all labels lie in a list `Zs` of distinct words, then the role sequences of the block
walks with a given entry label lie in one finite list; with `walk_determined`, there are finitely many such walks. -/
theorem walks_finite (κ : Word → ℕ) (x : Word) (Zs : List Word) (hZ : Zs.Nodup) (hall : ∀ u, FactorMinimal3 u → u ∈ Zs) :
    ∃ R : List (List Role), ∀ W, IsBlockWalk κ x W → W.map Step.role ∈ R := by
  obtain ⟨R, hR⟩ := kept_finite κ x Zs hZ hall
  exact ⟨R, fun W hW => hR W (recorded_iff.mpr hW).1⟩

end Zimin.F42.BlockWalks
