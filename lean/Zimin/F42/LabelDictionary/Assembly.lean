import Zimin.F42.LabelDictionary.Lemmas

/-!
# Boundary and dictionary — Assembly: the general lemmas (no data)

Imports only `Lemmas`. No table, no check module, no dictionary data: every lemma is stated over abstract lists, tries
and enumerations, and the modules that use it (S, G, `Minimal`, `Pairs`, `Dictionary`) only instantiate it.

* `CSem`, `csem_of_cuts`, `csem_append` — the check (C) as a property of a list of pairs: every second component lies
  in the trie; `BSem` — the pair semantics `PSem` of an interval together with (C); `bsem_mk`, `bsem_append` (gluing
  of adjacent intervals; a gap or an overlap does not typecheck, as for `psem_append`).
* `all_range_split` — a Boolean check over an interval of IDs from the checks of two adjacent parts.
* `getD_of_lt`, `SCov`, `scov_of_rows`, `scov_all`, `all_append_mem` — the check (S) of the labels of one part, by
  rank, and of a list of parts.
* `label_unique` — uniqueness of the label of a boundary word, from `boundary_shortest_exists` and `shortest_unique`.
* `enum_mem`, `enum_strictMono`, `enum_injective`, `enum_minimal`, `enum_covers`, `extN`, `extN_lt`, `enum_eq`,
  `enum_unique_fin` — the statements about the numbering, for the enumeration `i ↦ lab.getD i []` of a sorted list
  without repetitions whose elements are exactly the minimal labels (`enum_eq` reduces to `enum_unique`).
-/

set_option maxRecDepth 100000
namespace Zimin.F42.LabelDictionary
open Words

/-! ## The check (C) and the pairs of an interval -/

/-- Every second component of `E` lies in the trie `t`. -/
def CSem (t : Trie) (E : List (Word × Word)) : Prop := ∀ L z, (L, z) ∈ E → z ∈ t.words

theorem csem_of_cuts {m : ℕ} {t : Trie} {w : ℕ → Word} {d : ℕ → Branch m × Branch m} {s n : ℕ}
    (h : (List.range' s n).all (fun k => cutsIn t (d k)) = true) : CSem t (entriesOf w d s n) :=
  fun _ _ hp => cuts_mem h hp

theorem csem_append {t : Trie} {E₁ E₂ : List (Word × Word)} (h₁ : CSem t E₁) (h₂ : CSem t E₂) :
    CSem t (E₁ ++ E₂) := by
  intro L z hp
  rcases List.mem_append.mp hp with hp | hp
  · exact h₁ L z hp
  · exact h₂ L z hp

/-- The pair semantics of the IDs `[a, b)` together with the check (C) of the pairs. -/
def BSem (w : ℕ → Word) (t : Trie) (a b : ℕ) (E : List (Word × Word)) : Prop := PSem w a b E ∧ CSem t E

theorem bsem_mk {w : ℕ → Word} {t : Trie} {a b : ℕ} {E : List (Word × Word)} (h₁ : PSem w a b E)
    (h₂ : CSem t E) : BSem w t a b E :=
  ⟨h₁, h₂⟩

/-- Gluing two adjacent intervals; a gap or an overlap does not typecheck. -/
theorem bsem_append {w : ℕ → Word} {t : Trie} {a b e : ℕ} {E₁ E₂ : List (Word × Word)} (hab : a ≤ b) (hbe : b ≤ e)
    (h₁ : BSem w t a b E₁) (h₂ : BSem w t b e E₂) : BSem w t a e (E₁ ++ E₂) :=
  ⟨psem_append hab hbe h₁.1 h₂.1, csem_append h₁.2 h₂.2⟩

/-- A Boolean check of the IDs `[s, s + n₁ + n₂)` from the checks of the two adjacent parts. -/
theorem all_range_split {f : ℕ → Bool} {s n₁ n₂ : ℕ} (h₁ : (List.range' s n₁).all f = true)
    (h₂ : (List.range' (s + n₁) n₂).all f = true) : (List.range' s (n₁ + n₂)).all f = true := by
  rw [← List.range'_append_1, List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨h₁, h₂⟩

/-! ## The check (S) of a part of the dictionary -/

theorem getD_of_lt {l : List Word} {i : ℕ} (h : i < l.length) : l.getD i [] = l[i]'h := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The labels of the ranks `[a, b)` of `lab` are minimal. -/
def SCov (lab : List Word) (a b : ℕ) : Prop := ∀ r, a ≤ r → r < b → FactorMinimal3 (lab.getD r [])

theorem scov_of_rows {lab : List Word} {rows : List (ℕ × ℕ × ℕ)} {a n : ℕ}
    (hmin : ∀ t ∈ rows, FactorMinimal3 (lab.getD t.1 [])) (hr : rows.map Prod.fst = List.range' a n) :
    SCov lab a (a + n) := by
  intro r h1 h2
  have hm : r ∈ rows.map Prod.fst := by
    rw [hr]
    exact List.mem_range'_1.mpr ⟨h1, h2⟩
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact hmin t ht

theorem scov_all {lab : List Word} {n : ℕ} (hlen : lab.length = n) (h : SCov lab 0 n) :
    ∀ z ∈ lab, FactorMinimal3 z := by
  intro z hz
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hz
  have hm := h i (Nat.zero_le i) (by omega)
  rw [getD_of_lt hi, he] at hm
  exact hm

theorem all_append_mem {P : Word → Prop} {l₁ l₂ : List Word} (h₁ : ∀ z ∈ l₁, P z) (h₂ : ∀ z ∈ l₂, P z) :
    ∀ z ∈ l₁ ++ l₂, P z := by
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · exact h₁ z hz
  · exact h₂ z hz

/-! ## The label of a boundary word (uniqueness) -/

theorem label_unique {L : Word} (hL : Boundary3 L) : ∃! z, ShortestSuffix3 L z := by
  obtain ⟨z, hz⟩ := boundary_shortest_exists hL
  exact ⟨z, hz, fun y hy => shortest_unique hy hz⟩

/-! ## The canonical enumeration -/

theorem enum_mem {lab : List Word} {n : ℕ} (hlen : lab.length = n) (f : Fin n → Word)
    (hf : ∀ i : Fin n, f i = lab.getD i.val []) (i : Fin n) : f i ∈ lab := by
  have hi : i.val < lab.length := by
    have := i.isLt
    omega
  rw [hf i, getD_of_lt hi]
  exact List.getElem_mem hi

theorem enum_strictMono {lab : List Word} {n : ℕ} (hlen : lab.length = n) (hs : lab.Pairwise WLex)
    (f : Fin n → Word) (hf : ∀ i : Fin n, f i = lab.getD i.val []) :
    ∀ i j : Fin n, i < j → WLex (f i) (f j) := by
  intro i j hij
  have hi : i.val < lab.length := by
    have := i.isLt
    omega
  have hj : j.val < lab.length := by
    have := j.isLt
    omega
  rw [hf i, hf j, getD_of_lt hi, getD_of_lt hj]
  exact List.pairwise_iff_getElem.mp hs i.val j.val hi hj (Fin.lt_iff_val_lt_val.mp hij)

theorem enum_injective {n : ℕ} (f : Fin n → Word) (hm : ∀ i j : Fin n, i < j → WLex (f i) (f j)) :
    Function.Injective f := by
  intro i j h
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
  · have hw := hm i j (Fin.lt_iff_val_lt_val.mpr hij)
    rw [h] at hw
    exact absurd hw (wlex_irrefl _)
  · exact Fin.ext hij
  · have hw := hm j i (Fin.lt_iff_val_lt_val.mpr hij)
    rw [h] at hw
    exact absurd hw (wlex_irrefl _)

theorem enum_minimal {lab : List Word} {n : ℕ} (hlen : lab.length = n) (hex : ∀ z, z ∈ lab ↔ FactorMinimal3 z)
    (f : Fin n → Word) (hf : ∀ i : Fin n, f i = lab.getD i.val []) : ∀ i, FactorMinimal3 (f i) :=
  fun i => (hex _).mp (enum_mem hlen f hf i)

theorem enum_covers {lab : List Word} {n : ℕ} (hlen : lab.length = n) (hs : lab.Pairwise WLex)
    (hex : ∀ z, z ∈ lab ↔ FactorMinimal3 z) (f : Fin n → Word) (hf : ∀ i : Fin n, f i = lab.getD i.val []) :
    ∀ z, FactorMinimal3 z → ∃! i, f i = z := by
  intro z hz
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp ((hex z).mpr hz)
  have hkn : k < n := by omega
  have hfk : f ⟨k, hkn⟩ = z := by
    rw [hf ⟨k, hkn⟩]
    show lab.getD k [] = z
    rw [getD_of_lt hk]
    exact he
  exact ⟨⟨k, hkn⟩, hfk, fun j hj => enum_injective f (enum_strictMono hlen hs f hf) (hj.trans hfk.symm)⟩

/-- An enumeration of `n` words extended by `[]` beyond `n`. -/
def extN {n : ℕ} (f : Fin n → Word) (k : ℕ) : Word := if h : k < n then f ⟨k, h⟩ else []

theorem extN_lt {n : ℕ} (f : Fin n → Word) {k : ℕ} (h : k < n) : extN f k = f ⟨k, h⟩ := by
  unfold extN
  rw [dif_pos h]

/-- Two strictly increasing enumerations of the same set of `n` words are equal (through `enum_unique`). -/
theorem enum_eq {n : ℕ} (f g : Fin n → Word) (hf : ∀ i j : Fin n, i < j → WLex (f i) (f j))
    (hg : ∀ i j : Fin n, i < j → WLex (g i) (g j)) (hfg : ∀ i, ∃ j, g j = f i) (hgf : ∀ i, ∃ j, f j = g i) :
    f = g := by
  have key := enum_unique n (extN f) (extN g)
    (fun i j hij hj => by
      rw [extN_lt f (Nat.lt_trans hij hj), extN_lt f hj]
      exact hf ⟨i, Nat.lt_trans hij hj⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr hij))
    (fun i j hij hj => by
      rw [extN_lt g (Nat.lt_trans hij hj), extN_lt g hj]
      exact hg ⟨i, Nat.lt_trans hij hj⟩ ⟨j, hj⟩ (Fin.mk_lt_mk.mpr hij))
    (fun i hi => by
      obtain ⟨j, hj⟩ := hfg ⟨i, hi⟩
      refine ⟨j.val, j.isLt, ?_⟩
      rw [extN_lt g j.isLt, extN_lt f hi]
      exact hj)
    (fun i hi => by
      obtain ⟨j, hj⟩ := hgf ⟨i, hi⟩
      refine ⟨j.val, j.isLt, ?_⟩
      rw [extN_lt f j.isLt, extN_lt g hi]
      exact hj)
  funext i
  have hk := key i.val i.isLt
  rw [extN_lt f i.isLt, extN_lt g i.isLt] at hk
  exact hk

/-- A strictly increasing enumeration of exactly the minimal labels is the enumeration of `lab`. -/
theorem enum_unique_fin {lab : List Word} {n : ℕ} (hlen : lab.length = n) (hs : lab.Pairwise WLex)
    (hex : ∀ z, z ∈ lab ↔ FactorMinimal3 z) (f : Fin n → Word) (hf : ∀ i : Fin n, f i = lab.getD i.val [])
    (g : Fin n → Word) (hg : ∀ i j : Fin n, i < j → WLex (g i) (g j))
    (hcov : ∀ z, FactorMinimal3 z ↔ ∃ i, g i = z) : g = f := by
  refine enum_eq g f hg (enum_strictMono hlen hs f hf) (fun i => ?_) (fun i => ?_)
  · obtain ⟨j, hj, _⟩ := enum_covers hlen hs hex f hf (g i) ((hcov (g i)).mpr ⟨i, rfl⟩)
    exact ⟨j, hj⟩
  · exact (hcov (f i)).mp (enum_minimal hlen hex f hf i)
end Zimin.F42.LabelDictionary
