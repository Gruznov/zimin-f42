import Zimin.F42.Certificate
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm

/-!
# Boundary and dictionary — general lemmas (no data)

Imports only `Certificate` (with `Checker`, `Semantics`, `Words`) and two external modules (`Mathlib.Data.List.Nodup`,
`Batteries.Data.List.Perm`). No table, no check module.

* `WLex` — the lexicographic order of binary words (`false < true`, a proper prefix first); `wlex_irrefl`, `wlex_asymm`;
  `enum_unique`: two strictly increasing enumerations of the same finite set agree.
* `Trie` — the dictionary representation: `words` (in the order `WLex`), `mem` (descent, one step per letter);
  `words_pairwise`, `words_nodup` — order and no repetitions from the structure; `mem_sound`.
* `factor_cases`, `minimal_of_parts` — an instance of Z₃ whose `dropLast` and `tail` are free is a minimal
  instance; `sRow`, `sRow_sound` — the Boolean row of the check (S) and its meaning.
* `branchCut`, `cutPairs`, `entriesOf`, `memCut`, `cutsIn` — the pairs of a descriptor function in the order of ID and
  letter, and the Boolean check (C) that their suffixes lie in a trie; `cuts_mem` — its meaning.
* `DescSem`, `PSem`, `psem_piece`, `psem_append` — pair semantics of an interval of IDs, with the structural
  sublist of the extensions; gluing needs adjacent intervals.
* `ext2`, `extensions`, `extensions_nodup`, `ext_count`, `boundary_iff`, `mem_boundaryWords`,
  `psem_exact`, `psem_words`, `psem_nodup`, `psem_length` (the exact boundary pairs and their count).
-/

set_option maxRecDepth 100000
namespace Zimin.F42.LabelDictionary
open Words

/-! ## The binary order -/

/-- The lexicographic order of binary words: `false < true`, a proper prefix first. -/
abbrev WLex (x y : Word) : Prop := List.Lex (fun a b => a = false ∧ b = true) x y

theorem wlex_irrefl (x : Word) : ¬ WLex x x :=
  List.lex_irrefl (r := fun a b : Bool => a = false ∧ b = true)
    (fun _ h => absurd (h.1.symm.trans h.2) (by decide)) x

theorem wlex_asymm {x y : Word} (h : WLex x y) : ¬ WLex y x :=
  List.lex_asymm (r := fun a b : Bool => a = false ∧ b = true)
    (fun h1 h2 => absurd (h1.1.symm.trans h2.2) (by decide)) h

/-- Two strictly increasing enumerations of the same set of `n` words agree. -/
theorem enum_unique (n : ℕ) (f g : ℕ → Word)
    (hf : ∀ i j, i < j → j < n → WLex (f i) (f j)) (hg : ∀ i j, i < j → j < n → WLex (g i) (g j))
    (hfg : ∀ i, i < n → ∃ j, j < n ∧ g j = f i) (hgf : ∀ i, i < n → ∃ j, j < n ∧ f j = g i) :
    ∀ i, i < n → f i = g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    obtain ⟨j, hj, hgj⟩ := hfg i hi
    obtain ⟨j', hj', hfj'⟩ := hgf i hi
    rcases Nat.lt_trichotomy j i with hlt | heq | hgt
    · exfalso
      have h1 := ih j hlt hj
      have h2 := hf j i hlt hi
      rw [h1, hgj] at h2
      exact wlex_irrefl _ h2
    · subst heq
      exact hgj.symm
    · rcases Nat.lt_trichotomy j' i with hlt' | heq' | hgt'
      · exfalso
        have h1 := ih j' hlt' hj'
        have h2 := hg j' i hlt' hi
        rw [← h1, hfj'] at h2
        exact wlex_irrefl _ h2
      · subst heq'
        exact hfj'
      · exfalso
        have h1 := hg i j hgt hj
        have h2 := hf i j' hgt' hj'
        rw [hgj] at h1
        rw [hfj'] at h2
        exact wlex_asymm h1 h2

/-! ## The dictionary as a binary trie -/

/-- `node stop zero one` holds the empty word iff `stop`, and `false :: w` (`true :: w`) iff `zero` (`one`) holds `w`. -/
inductive Trie where
  | empty : Trie
  | node (stop : Bool) (zero one : Trie) : Trie

namespace Trie

def stopList : Bool → List Word
  | false => []
  | true => [[]]

/-- The words of a trie in the order `WLex`: the empty word if `stop` is set, then the words of `zero` with the letter
`false` in front, then the words of `one` with `true` in front. -/
def words : Trie → List Word
  | empty => []
  | node s z o => stopList s ++ ((words z).map (List.cons false) ++ (words o).map (List.cons true))

/-- Membership by descent: one step per letter. -/
def mem : Trie → Word → Bool
  | empty, _ => false
  | node s _ _, [] => s
  | node _ z _, false :: w => mem z w
  | node _ _ o, true :: w => mem o w

theorem mem_stopList {s : Bool} {a : Word} (h : a ∈ stopList s) : a = [] := by
  cases s
  · exact absurd h List.not_mem_nil
  · exact List.mem_singleton.mp h

/-- The descent is sound for the listed words. -/
theorem mem_sound : ∀ (t : Trie) (w : Word), mem t w = true → w ∈ words t := fun t w h =>
  match t, w, h with
  | empty, _, h => absurd h (by simp [mem])
  | node s z o, [], h => by
    cases s with
    | false => exact absurd h (by simp [mem])
    | true =>
      show [] ∈ stopList true ++ ((words z).map (List.cons false) ++ (words o).map (List.cons true))
      exact List.mem_append_left _ (List.mem_singleton_self _)
  | node s z o, false :: w, h => by
    show false :: w ∈ stopList s ++ ((words z).map (List.cons false) ++ (words o).map (List.cons true))
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (mem_sound z w h)))
  | node s z o, true :: w, h => by
    show true :: w ∈ stopList s ++ ((words z).map (List.cons false) ++ (words o).map (List.cons true))
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem (mem_sound o w h)))

/-- The words of a trie are strictly increasing in `WLex`, by the structure alone. -/
theorem words_pairwise : ∀ t : Trie, (words t).Pairwise WLex := fun t =>
  match t with
  | empty => List.Pairwise.nil
  | node s z o => by
    have hz : ((words z).map (List.cons false)).Pairwise WLex :=
      List.Pairwise.map (List.cons false) (fun _ _ h => List.Lex.cons h) (words_pairwise z)
    have ho : ((words o).map (List.cons true)).Pairwise WLex :=
      List.Pairwise.map (List.cons true) (fun _ _ h => List.Lex.cons h) (words_pairwise o)
    have hzo : ((words z).map (List.cons false) ++ (words o).map (List.cons true)).Pairwise WLex := by
      refine List.pairwise_append.mpr ⟨hz, ho, ?_⟩
      intro a ha b hb
      obtain ⟨a', _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b', _, rfl⟩ := List.mem_map.mp hb
      exact List.Lex.rel ⟨rfl, rfl⟩
    show (stopList s ++ ((words z).map (List.cons false) ++ (words o).map (List.cons true))).Pairwise WLex
    refine List.pairwise_append.mpr ⟨?_, hzo, ?_⟩
    · cases s
      · exact List.Pairwise.nil
      · exact List.pairwise_singleton _ _
    · intro a ha b hb
      have ha' : a = [] := mem_stopList ha
      subst ha'
      have hb' : ∃ c b', b = c :: b' := by
        rcases List.mem_append.mp hb with h | h
        · obtain ⟨b', _, rfl⟩ := List.mem_map.mp h
          exact ⟨false, b', rfl⟩
        · obtain ⟨b', _, rfl⟩ := List.mem_map.mp h
          exact ⟨true, b', rfl⟩
      obtain ⟨c, b', rfl⟩ := hb'
      exact List.Lex.nil

theorem words_nodup (t : Trie) : (words t).Nodup := by
  apply (words_pairwise t).imp
  intro a b hab he
  subst he
  exact wlex_irrefl a hab

end Trie

/-! ## Minimality (S) -/

theorem factor_cases {y z : Word} (hy : Factor y z) (hlt : y.length < z.length) :
    Factor y z.dropLast ∨ Factor y z.tail := by
  obtain ⟨a, b, rfl⟩ := hy
  rcases List.eq_nil_or_concat b with rfl | ⟨b', c, rfl⟩
  · cases a with
    | nil => simp at hlt
    | cons _ a' => exact Or.inr ⟨a', [], by simp⟩
  · left
    refine ⟨a, b', ?_⟩
    rw [List.concat_eq_append, ← List.append_assoc, List.dropLast_concat]

/-- An instance of Z₃ whose two maximal proper factors are free is a minimal instance. -/
theorem minimal_of_parts {z : Word} (hz : Instance 3 z) (h1 : Free 3 z.dropLast) (h2 : Free 3 z.tail) :
    FactorMinimal3 z :=
  ⟨hz, fun y hy hlt hi => (factor_cases hy hlt).elim (fun h => h1 ⟨y, hi, h⟩) (fun h => h2 ⟨y, hi, h⟩)⟩

/-- One row `(r, k₁, k₂)` of the check (S): the label of rank `r` of `lab` is an instance of Z₃, and its `dropLast` and
`tail` are the words of `k₁` and `k₂`. -/
def sRow (lab : List Word) (w : ℕ → Word) (t : ℕ × ℕ × ℕ) : Bool :=
  checkInstance 3 (lab.getD t.1 []) && decide ((lab.getD t.1 []).dropLast = w t.2.1) &&
    decide ((lab.getD t.1 []).tail = w t.2.2)

theorem sRow_sound {lab : List Word} {w : ℕ → Word} (hfree : ∀ k, Free 3 (w k)) {t : ℕ × ℕ × ℕ}
    (h : sRow lab w t = true) : FactorMinimal3 (lab.getD t.1 []) := by
  simp only [sRow, Bool.and_eq_true, decide_eq_true_eq] at h
  refine minimal_of_parts ((checkInstance_iff 3 _).mp h.1.1) ?_ ?_
  · rw [h.1.2]
    exact hfree _
  · rw [h.2]
    exact hfree _

/-! ## Pairs of a descriptor function and the check (C) -/

def sel {α : Type} : Bool → α × α → α
  | false, e => e.1
  | true, e => e.2

def branchCut {m : ℕ} (u : Word) (b : Bool) : Branch m → List (Word × Word)
  | .live _ => []
  | .cut _ z => [(u ++ [b], z)]
  | .missing => []

def cutPairs {m : ℕ} (u : Word) (e : Branch m × Branch m) : List (Word × Word) :=
  branchCut u false e.1 ++ branchCut u true e.2

/-- The pairs `(w k ++ [b], z)` of the cut branches of the IDs `s … s + n - 1`, in the order of ID and letter. -/
def entriesOf {m : ℕ} (w : ℕ → Word) (d : ℕ → Branch m × Branch m) (s n : ℕ) : List (Word × Word) :=
  (List.range' s n).flatMap fun k => cutPairs (w k) (d k)

def memCut {m : ℕ} (t : Trie) : Branch m → Bool
  | .live _ => true
  | .cut _ z => t.mem z
  | .missing => true

/-- The Boolean check (C) of one descriptor pair: the suffix of every cut lies in the trie `t`. -/
def cutsIn {m : ℕ} (t : Trie) (e : Branch m × Branch m) : Bool := memCut t e.1 && memCut t e.2

theorem branchCut_mem {m : ℕ} {u : Word} {b : Bool} {e : Branch m} {L z : Word}
    (h : (L, z) ∈ branchCut u b e) : (∃ wit, e = .cut wit z) ∧ L = u ++ [b] := by
  cases e with
  | live _ => exact absurd h List.not_mem_nil
  | cut wit z' =>
    have h' : (L, z) = (u ++ [b], z') := List.mem_singleton.mp h
    simp only [Prod.mk.injEq] at h'
    exact ⟨⟨wit, by rw [h'.2]⟩, h'.1⟩
  | missing => exact absurd h List.not_mem_nil

theorem mem_entriesOf {m : ℕ} {w : ℕ → Word} {d : ℕ → Branch m × Branch m} {s n : ℕ} {L z : Word} :
    (L, z) ∈ entriesOf w d s n ↔ ∃ k c, s ≤ k ∧ k < s + n ∧ (L, z) ∈ branchCut (w k) c (sel c (d k)) := by
  unfold entriesOf cutPairs
  simp only [List.mem_flatMap, List.mem_range'_1, List.mem_append]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, h | h⟩
    · exact ⟨k, false, h1, h2, h⟩
    · exact ⟨k, true, h1, h2, h⟩
  · rintro ⟨k, c, h1, h2, h⟩
    cases c with
    | false => exact ⟨k, ⟨h1, h2⟩, Or.inl h⟩
    | true => exact ⟨k, ⟨h1, h2⟩, Or.inr h⟩

/-- The meaning of a passed check (C): every suffix of the pairs lies in the trie. -/
theorem cuts_mem {m : ℕ} {t : Trie} {w : ℕ → Word} {d : ℕ → Branch m × Branch m} {s n : ℕ}
    (h : (List.range' s n).all (fun k => cutsIn t (d k)) = true) {L z : Word} (hp : (L, z) ∈ entriesOf w d s n) :
    z ∈ t.words := by
  obtain ⟨k, c, h1, h2, hk⟩ := mem_entriesOf.mp hp
  obtain ⟨⟨wit, he⟩, _⟩ := branchCut_mem hk
  have hc := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)
  simp only [cutsIn, Bool.and_eq_true] at hc
  have hm : memCut t (sel c (d k)) = true := by
    cases c with
    | false => exact hc.1
    | true => exact hc.2
  rw [he] at hm
  exact Trie.mem_sound t z hm

/-! ## Pair semantics of an interval of IDs -/

/-- The one-letter extensions of the word of `k`. -/
def ext2 (w : ℕ → Word) (k : ℕ) : List Word := [w k ++ [false], w k ++ [true]]

/-- All one-letter extensions of `w 0, …, w (N - 1)`, in the order of ID and letter. -/
def extensions (w : ℕ → Word) (N : ℕ) : List Word := (List.range N).flatMap (ext2 w)

/-- What a checked descriptor says about the extension `u ++ [c]` (`rowW` — the words of the rows). -/
def DescSem {m : ℕ} (rowW : Fin m → Word) (u : Word) (c : Bool) : Branch m → Prop
  | .live j => rowW j = u ++ [c]
  | .cut _ z => Contains 3 (u ++ [c]) ∧ ShortestSuffix3 (u ++ [c]) z
  | .missing => False

/-- `E` lists exactly the boundary words `w k ++ [c]` with `a ≤ k < b` and their shortest suffixes, and its first
components are a sublist of the extensions of `[a, b)` (the structural order of ID and letter). -/
def PSem (w : ℕ → Word) (a b : ℕ) (E : List (Word × Word)) : Prop :=
  (∀ L z, (L, z) ∈ E ↔ ∃ k c, a ≤ k ∧ k < b ∧ L = w k ++ [c] ∧ Boundary3 L ∧ ShortestSuffix3 L z) ∧
    List.Sublist (E.map Prod.fst) ((List.range' a (b - a)).flatMap (ext2 w))

theorem flatMap_sublist {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a ∈ l, List.Sublist (f a) (g a)) :
    List.Sublist (l.flatMap f) (l.flatMap g) := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem a hb))

theorem branchCut_fst {m : ℕ} (u : Word) (b : Bool) (e : Branch m) :
    List.Sublist ((branchCut u b e).map Prod.fst) [u ++ [b]] := by
  cases e with
  | live _ => exact List.nil_sublist _
  | cut _ _ => exact List.Sublist.refl _
  | missing => exact List.nil_sublist _

theorem cutPairs_fst {m : ℕ} (u : Word) (e : Branch m × Branch m) :
    List.Sublist ((cutPairs u e).map Prod.fst) [u ++ [false], u ++ [true]] := by
  unfold cutPairs
  rw [List.map_append]
  exact (branchCut_fst u false e.1).append (branchCut_fst u true e.2)

theorem entriesOf_fst {m : ℕ} (w : ℕ → Word) (d : ℕ → Branch m × Branch m) (s n : ℕ) :
    List.Sublist ((entriesOf w d s n).map Prod.fst) ((List.range' s n).flatMap (ext2 w)) := by
  unfold entriesOf
  rw [List.map_flatMap]
  exact flatMap_sublist _ _ _ (fun k _ => cutPairs_fst (w k) (d k))

/-- A descriptor function whose every descriptor on `[s, s + n)` is checked (`hsem`) gives the
pair semantics of its pairs. `hfree` — the words are free; `hrow` — the rows' words are free. -/
theorem psem_piece {m : ℕ} (w : ℕ → Word) (rowW : Fin m → Word) (d : ℕ → Branch m × Branch m) (s n : ℕ)
    (hfree : ∀ k, Free 3 (w k)) (hrow : ∀ j, Free 3 (rowW j))
    (hsem : ∀ k, s ≤ k → k < s + n → ∀ c, DescSem rowW (w k) c (sel c (d k))) :
    PSem w s (s + n) (entriesOf w d s n) := by
  refine ⟨fun L z => ?_, ?_⟩
  · rw [mem_entriesOf]
    constructor
    · rintro ⟨k, c, h1, h2, h⟩
      obtain ⟨⟨wit, he⟩, hL⟩ := branchCut_mem h
      have hs := hsem k h1 h2 c
      rw [he] at hs
      refine ⟨k, c, h1, h2, hL, ⟨w k, c, hL, hfree k, ?_⟩, ?_⟩
      · rw [hL]
        exact hs.1
      · rw [hL]
        exact hs.2
    · rintro ⟨k, c, h1, h2, hL, hB, hS⟩
      refine ⟨k, c, h1, h2, ?_⟩
      have hs := hsem k h1 h2 c
      obtain ⟨_, _, _, _, hcL⟩ := hB
      cases he : sel c (d k) with
      | live j =>
        rw [he] at hs
        exact absurd hcL (by rw [hL, ← hs]; exact hrow j)
      | cut wit z' =>
        rw [he] at hs
        have hS' : ShortestSuffix3 (w k ++ [c]) z := by
          rw [← hL]
          exact hS
        rw [shortest_unique hs.2 hS', hL]
        exact List.mem_singleton_self _
      | missing =>
        rw [he] at hs
        exact False.elim hs
  · rw [Nat.add_sub_cancel_left]
    exact entriesOf_fst w d s n

/-- Gluing two adjacent intervals; a gap or an overlap does not typecheck. -/
theorem psem_append {w : ℕ → Word} {a b e : ℕ} {E₁ E₂ : List (Word × Word)} (hab : a ≤ b) (hbe : b ≤ e)
    (h₁ : PSem w a b E₁) (h₂ : PSem w b e E₂) : PSem w a e (E₁ ++ E₂) := by
  refine ⟨fun L z => ?_, ?_⟩
  · rw [List.mem_append, h₁.1, h₂.1]
    constructor
    · rintro (⟨k, c, h1, h2, h3⟩ | ⟨k, c, h1, h2, h3⟩)
      · exact ⟨k, c, h1, by omega, h3⟩
      · exact ⟨k, c, by omega, h2, h3⟩
    · rintro ⟨k, c, h1, h2, h3⟩
      by_cases hk : k < b
      · exact Or.inl ⟨k, c, h1, hk, h3⟩
      · exact Or.inr ⟨k, c, by omega, h2, h3⟩
  · have hr : List.range' a (e - a) = List.range' a (b - a) ++ List.range' b (e - b) := by
      have h1 : a + (b - a) = b := by omega
      have h2 : (b - a) + (e - b) = e - a := by omega
      rw [← h2, ← List.range'_append_1, h1]
    rw [List.map_append, hr, List.flatMap_append]
    exact h₁.2.append h₂.2

/-! ## Extensions, the boundary as a set, counting -/

theorem length_extensions (w : ℕ → Word) (N : ℕ) : (extensions w N).length = 2 * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    unfold extensions at ih ⊢
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ext2, List.length_cons, List.length_nil] <;> omega

theorem nodup_flatMap_of {α β : Type} (f : α → List β) : ∀ (l : List α), l.Nodup → (∀ a ∈ l, (f a).Nodup) →
    (∀ a ∈ l, ∀ b ∈ l, ∀ x, x ∈ f a → x ∈ f b → a = b) → (l.flatMap f).Nodup := fun l hl h1 h2 =>
  match l, hl, h1, h2 with
  | [], _, _, _ => List.nodup_nil
  | a :: l, hl, h1, h2 => by
    rw [List.flatMap_cons]
    have hl' := List.nodup_cons.mp hl
    refine List.nodup_append.mpr ⟨h1 a List.mem_cons_self,
      nodup_flatMap_of f l hl'.2 (fun b hb => h1 b (List.mem_cons_of_mem a hb))
        (fun b hb c hc x hx hx' => h2 b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) x hx hx'), ?_⟩
    intro x hx hx'
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hx'
    have hab := h2 a List.mem_cons_self b (List.mem_cons_of_mem a hb) x hx hxb
    subst hab
    exact hl'.1 hb

theorem mem_ext2 {w : ℕ → Word} {k : ℕ} {x : Word} (hx : x ∈ ext2 w k) : ∃ c : Bool, x = w k ++ [c] := by
  rcases List.mem_cons.mp hx with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, List.mem_singleton.mp h⟩

theorem ext2_mem (w : ℕ → Word) (k : ℕ) (c : Bool) : w k ++ [c] ∈ ext2 w k := by
  cases c
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)

/-- The extensions have no repetitions when the words have none. -/
theorem extensions_nodup (w : ℕ → Word) (N : ℕ) (h : ((List.range N).map w).Nodup) : (extensions w N).Nodup := by
  have hinj := (List.nodup_map_iff_inj_on List.nodup_range).mp h
  refine nodup_flatMap_of (ext2 w) (List.range N) List.nodup_range (fun k _ => ?_) (fun i hi j hj x hx hx' => ?_)
  · refine List.nodup_cons.mpr ⟨fun hm => ?_, List.pairwise_singleton _ _⟩
    have he := List.append_inj' (List.mem_singleton.mp hm) rfl
    exact absurd he.2 (by decide)
  · obtain ⟨b, hb⟩ := mem_ext2 hx
    obtain ⟨b', hb'⟩ := mem_ext2 hx'
    exact hinj i hi j hj (List.append_inj' (hb.symm.trans hb') rfl).1

/-- With an exact list `F` of the free words, a word is a boundary word iff it is a one-letter
extension of a word of `F` that is not in `F`. -/
theorem boundary_iff (w : ℕ → Word) (N : ℕ) (F : List Word) (hF : F = (List.range N).map w)
    (hc : ∀ v : Word, Free 3 v ↔ v ∈ F) (L : Word) :
    Boundary3 L ↔ ∃ k c, k < N ∧ L = w k ++ [c] ∧ L ∉ F := by
  constructor
  · rintro ⟨u, c, hL, hu, hcL⟩
    have huF := (hc u).mp hu
    rw [hF] at huF
    obtain ⟨k, hk, hku⟩ := List.mem_map.mp huF
    exact ⟨k, c, List.mem_range.mp hk, by rw [hL, hku], fun hLF => (hc L).mpr hLF hcL⟩
  · rintro ⟨k, c, hk, hL, hLF⟩
    have hwk : w k ∈ F := by
      rw [hF]
      exact List.mem_map_of_mem (List.mem_range.mpr hk)
    exact ⟨w k, c, hL, (hc (w k)).mpr hwk, Classical.byContradiction fun hn => hLF ((hc L).mp hn)⟩

theorem mem_boundaryWords (w : ℕ → Word) (N : ℕ) (F : List Word) (hF : F = (List.range N).map w)
    (hc : ∀ v : Word, Free 3 v ↔ v ∈ F) (L : Word) :
    L ∈ (extensions w N).filter (fun L => decide (L ∉ F)) ↔ Boundary3 L := by
  rw [boundary_iff w N F hF hc L, List.mem_filter]
  constructor
  · rintro ⟨hL, hLF⟩
    obtain ⟨k, hk, hLk⟩ := List.mem_flatMap.mp hL
    obtain ⟨c, hc'⟩ := mem_ext2 hLk
    exact ⟨k, c, List.mem_range.mp hk, hc', of_decide_eq_true hLF⟩
  · rintro ⟨k, c, hk, hL, hLF⟩
    refine ⟨List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, ?_⟩, decide_eq_true hLF⟩
    rw [hL]
    exact ext2_mem w k c

/-- If `F` (the words of `N` IDs) has no repetitions, is closed under deleting the last letter and holds exactly one
empty word, then exactly `2N − (N − 1) = N + 1` extensions lie outside `F`. -/
theorem ext_count (w : ℕ → Word) (N : ℕ) (F : List Word) (hF : F = (List.range N).map w) (hnd : F.Nodup)
    (hpre : ∀ u c, u ++ [c] ∈ F → u ∈ F) (h0 : (F.filter fun v => v.length = 0).length = 1) :
    ((extensions w N).filter fun L => decide (L ∉ F)).length = N + 1 := by
  have hE : (extensions w N).Nodup := extensions_nodup w N (by rw [← hF]; exact hnd)
  have hlenE := length_extensions w N
  have hlenF : F.length = N := by rw [hF, List.length_map, List.length_range]
  have hperm : List.Perm ((extensions w N).filter fun L => decide (L ∈ F)) (F.filter fun v => !decide (v.length = 0)) := by
    refine (List.perm_ext_iff_of_nodup (hE.filter _) (hnd.filter _)).mpr (fun v => ?_)
    rw [List.mem_filter, List.mem_filter]
    constructor
    · rintro ⟨hv, hvF⟩
      refine ⟨of_decide_eq_true hvF, ?_⟩
      obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hv
      obtain ⟨c, hvc⟩ := mem_ext2 hk
      have hl : v.length ≠ 0 := by
        rw [hvc, List.length_append, List.length_singleton]
        omega
      show (!decide (v.length = 0)) = true
      rw [decide_eq_false hl] <;> rfl
    · rintro ⟨hvF, hv0⟩
      refine ⟨?_, decide_eq_true hvF⟩
      rcases List.eq_nil_or_concat v with h | ⟨u, c, h⟩
      · exfalso
        rw [h] at hv0
        exact absurd hv0 (by decide)
      · rw [List.concat_eq_append] at h
        rw [h] at hvF
        have huF := hpre u c hvF
        rw [hF] at huF
        obtain ⟨k, hk, hku⟩ := List.mem_map.mp huF
        rw [h]
        refine List.mem_flatMap.mpr ⟨k, hk, ?_⟩
        rw [← hku]
        exact ext2_mem w k c
  have h1 : (extensions w N).length = ((extensions w N).filter fun L => decide (L ∈ F)).length +
      ((extensions w N).filter fun L => !decide (L ∈ F)).length := List.length_eq_length_filter_add _
  have h2 : F.length = (F.filter fun v => decide (v.length = 0)).length +
      (F.filter fun v => !decide (v.length = 0)).length := List.length_eq_length_filter_add _
  have hq : ((extensions w N).filter fun L => decide (L ∉ F)) = (extensions w N).filter fun L => !decide (L ∈ F) :=
    List.filter_congr (fun L _ => decide_not)
  have hp := hperm.length_eq
  rw [hq]
  omega

/-! ## From an interval semantics over all IDs to the boundary (abstractly) -/

/-- Over all IDs `[0, N)` the pair semantics is the exact boundary relation. -/
theorem psem_exact (w : ℕ → Word) (N : ℕ) (F : List Word) (hF : F = (List.range N).map w)
    (hc : ∀ v : Word, Free 3 v ↔ v ∈ F) (E : List (Word × Word)) (hE : PSem w 0 N E) (L z : Word) :
    (L, z) ∈ E ↔ Boundary3 L ∧ ShortestSuffix3 L z := by
  rw [hE.1]
  constructor
  · rintro ⟨_, _, _, _, _, hB, hS⟩
    exact ⟨hB, hS⟩
  · rintro ⟨hB, hS⟩
    obtain ⟨u, b, hL, hu, hcL⟩ := hB
    have huF := (hc u).mp hu
    rw [hF] at huF
    obtain ⟨k, hk, hku⟩ := List.mem_map.mp huF
    exact ⟨k, b, Nat.zero_le k, List.mem_range.mp hk, by rw [hL, hku], ⟨u, b, hL, hu, hcL⟩, hS⟩

theorem psem_words (w : ℕ → Word) (N : ℕ) (F : List Word) (hF : F = (List.range N).map w)
    (hc : ∀ v : Word, Free 3 v ↔ v ∈ F) (E : List (Word × Word)) (hE : PSem w 0 N E) (L : Word) :
    L ∈ E.map Prod.fst ↔ Boundary3 L := by
  constructor
  · intro hm
    obtain ⟨⟨L', z⟩, hp, rfl⟩ := List.mem_map.mp hm
    exact ((psem_exact w N F hF hc E hE L' z).mp hp).1
  · intro hL
    obtain ⟨z, hz⟩ := boundary_shortest_exists hL
    exact List.mem_map.mpr ⟨(L, z), (psem_exact w N F hF hc E hE L z).mpr ⟨hL, hz⟩, rfl⟩

/-- The structural `Nodup`: the first components are a sublist of the extensions, which have no repetitions. -/
theorem psem_nodup (w : ℕ → Word) (N : ℕ) (hnd : ((List.range N).map w).Nodup) (E : List (Word × Word))
    (hE : PSem w 0 N E) : (E.map Prod.fst).Nodup := by
  have hs := hE.2
  rw [Nat.sub_zero, ← List.range_eq_range'] at hs
  exact List.Nodup.sublist hs (extensions_nodup w N hnd)

/-- By counting: as many pairs as boundary words, `N + 1`. -/
theorem psem_length (w : ℕ → Word) (N : ℕ) (F : List Word) (hF : F = (List.range N).map w) (hnd : F.Nodup)
    (hc : ∀ v : Word, Free 3 v ↔ v ∈ F) (hpre : ∀ u c, u ++ [c] ∈ F → u ∈ F)
    (h0 : (F.filter fun v => v.length = 0).length = 1) (E : List (Word × Word)) (hE : PSem w 0 N E) :
    E.length = N + 1 := by
  have hnd' : ((List.range N).map w).Nodup := by
    rw [← hF]
    exact hnd
  have hp : List.Perm (E.map Prod.fst) ((extensions w N).filter fun L => decide (L ∉ F)) :=
    (List.perm_ext_iff_of_nodup (psem_nodup w N hnd' E hE) ((extensions_nodup w N hnd').filter _)).mpr
      (fun L => (psem_words w N F hF hc E hE L).trans (mem_boundaryWords w N F hF hc L).symm)
  rw [← List.length_map Prod.fst, hp.length_eq]
  exact ext_count w N F hF hnd hpre h0
end Zimin.F42.LabelDictionary
