import Zimin.F42.Z3Core.Adapter

/-!
# Z3Upto11 — general lemmas (no data)

* `closure_complete_upto S L` — `closure_complete`, bounded by length: if `[] ∈ S` and
  every word of `S` shorter than `L` has each one-letter extension either in `S` or containing an
  instance of Z₃, then every free word of length ≤ `L` lies in `S`. Induction on the word from the
  right; only prefixes of the given word are visited, so nothing is assumed about longer words.
* `key_mono`, `nodup_of_key` — if an integer key strictly increases along `f 0, …, f (K-1)`, then the
  key is strictly monotone on `[0, K)` and the list `(List.range K).map f` has no repetitions.
* `IGood p a b` — the Boolean test `p` holds on every `k ∈ [a, b)`; `igood_trans` glues adjacent
  intervals, `igood_of_all` reads an interval off one `List.all` over `List.range'`.
* `all_append_true` — `List.all` over an append, used to compose the parts of a check module.
* `count_interval`, `count_of_iff` — the number of `k < n` in an interval `[a, b)` is `min b n - min a n`;
  so a filter of `List.range n` by a class test that holds exactly on `[a, b)` has length `b - a`. The
  counts of the length classes are read off these intervals, without a long `decide`.
* `BrPage` — the storage type of the branch pages: 256 pairs `(zero, one)` of `Branch`es.

Imports only `Z3Core.Adapter`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11
open Words

theorem closure_complete_upto (S : List Word) (L : ℕ) (root : [] ∈ S)
    (closed : ∀ u ∈ S, u.length < L → ∀ b : Bool, u ++ [b] ∈ S ∨ Contains 3 (u ++ [b])) :
    ∀ w : Word, w.length ≤ L → Free 3 w → w ∈ S := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ _ => root
  | append_singleton u b ih =>
    intro hl h
    have hlu : u.length < L := by
      have hl' := hl
      rw [List.length_append, List.length_singleton] at hl'
      omega
    have hu : Free 3 u := free_prefix h ⟨[b], rfl⟩
    exact (closed u (ih (Nat.le_of_lt hlu) hu) hlu b).resolve_right h

theorem key_mono (f : ℕ → Word) (key : Word → ℕ) (K : ℕ)
    (h : ∀ k, k + 1 < K → key (f k) < key (f (k + 1))) :
    ∀ i j, i < j → j < K → key (f i) < key (f j) := by
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hlt : i < j
    · exact Nat.lt_trans (ih hlt (by omega)) (h j (by omega))
    · have hji : i = j := by omega
      subst hji
      exact h _ hj

theorem nodup_of_key (f : ℕ → Word) (key : Word → ℕ) (K : ℕ)
    (h : ∀ k, k + 1 < K → key (f k) < key (f (k + 1))) : ((List.range K).map f).Nodup := by
  refine List.Nodup.map_on ?_ List.nodup_range
  intro x hx y hy hxy
  have hx' : x < K := List.mem_range.mp hx
  have hy' : y < K := List.mem_range.mp hy
  rcases Nat.lt_trichotomy x y with hlt | heq | hgt
  · have hk := key_mono f key K h x y hlt hy'
    rw [hxy] at hk
    exact absurd hk (Nat.lt_irrefl _)
  · exact heq
  · have hk := key_mono f key K h y x hgt hx'
    rw [hxy] at hk
    exact absurd hk (Nat.lt_irrefl _)

/-- The Boolean test `p` holds on every `k` with `a ≤ k < b`. -/
def IGood (p : ℕ → Bool) (a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → p k = true

theorem igood_trans {p : ℕ → Bool} {a b c : ℕ} (h1 : IGood p a b) (h2 : IGood p b c) :
    IGood p a c := by
  intro k ha hc
  by_cases hb : k < b
  · exact h1 k ha hb
  · exact h2 k (by omega) hc

theorem igood_of_all (p : ℕ → Bool) (s n : ℕ) (h : (List.range' s n).all p = true) :
    IGood p s (s + n) :=
  fun k h1 h2 => List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨h1, h2⟩)

theorem all_append_true {α : Type} (p : α → Bool) (a b : List α) :
    (a ++ b).all p = true ↔ a.all p = true ∧ b.all p = true := by
  simp [List.all_append]

/-- The number of `k < n` with `a ≤ k < b`. -/
theorem count_interval (a b : ℕ) : ∀ n : ℕ,
    ((List.range n).filter (fun k => decide (a ≤ k ∧ k < b))).length = min b n - min a n := by
  intro n
  induction n with
  | zero =>
    rw [List.range_zero, List.filter_nil, List.length_nil]
    omega
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, List.filter_cons, List.filter_nil]
    by_cases h : a ≤ n ∧ n < b
    · rw [if_pos (decide_eq_true h), List.length_singleton]
      omega
    · rw [if_neg (fun hd => h (of_decide_eq_true hd)), List.length_nil]
      omega

/-- A class test that holds below `n` exactly on `[a, b)` selects `b - a` numbers of `List.range n`. -/
theorem count_of_iff (f : ℕ → ℕ) (l a b n : ℕ) (hab : a ≤ b) (hbn : b ≤ n)
    (h : ∀ k, k < n → (f k = l ↔ a ≤ k ∧ k < b)) :
    ((List.range n).filter (fun k => decide (f k = l))).length = b - a := by
  have he : (List.range n).filter (fun k => decide (f k = l)) =
      (List.range n).filter (fun k => decide (a ≤ k ∧ k < b)) :=
    List.filter_congr (fun k hk => decide_eq_decide.mpr (h k (List.mem_range.mp hk)))
  rw [he, count_interval]
  omega

/-- One branch page: for each of its 256 offsets the pair of branch descriptors
`(zero, one)` of the ID `256·page + offset`. -/
structure BrPage where
  data : Array (Branch 77381 × Branch 77381)
  size_eq : data.size = 256

def BrPage.get (p : BrPage) (o : Fin 256) : Branch 77381 × Branch 77381 :=
  p.data[o.val]'(by rw [p.size_eq]; exact o.isLt)
end Zimin.F42.Z3Upto11
