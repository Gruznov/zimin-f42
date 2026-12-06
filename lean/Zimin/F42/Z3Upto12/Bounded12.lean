import Zimin.F42.Z3Upto11.Bounded

/-!
# Z3Upto12 — general lemmas (no data)

* `free_extend a K` — the induction of `nodes_free_below`, with a given base: if the words of all
  IDs below `a` are free and `node` holds on every ID of `[a, K)`, then the words of all IDs
  below `K` are free. `node` requires parent < i and tail < i (`node_spec`), so the induction never
  leaves `[0, K)`; nothing is assumed about IDs at or above `K`.
* `checkParent_congr` — `checkParent` of row `i` reads only rows with numbers ≤ `i`: the row `i`
  itself and its parent, which must be below `i` for the test to pass.
* `branch_congr` — `ShortCircuit.branch` reads only the word of a live child; a cut branch
  reads no row at all.

These are the three transfer lemmas: they let the results of `Z3Prefix` (`node` and
`Free` below 3584) and `Z3Upto11` (`brOk` below 1499) be used for the extended table without renumbering.
Imports only `Z3Upto11.Bounded`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12
open Words Z3Core

theorem free_extend {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)} (a K : ℕ)
    (hlo : ∀ j : Fin n, j.val < a → Words.Free 3 (rows j).word)
    (hnode : ∀ i : Fin n, a ≤ i.val → i.val < K → node rows tails i = true) :
    ∀ i : Fin n, i.val < K → Words.Free 3 (rows i).word := by
  have all : ∀ k, ∀ i : Fin n, i.val = k → i.val < K → Words.Free 3 (rows i).word := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik hiK
      by_cases ha : i.val < a
      · exact hlo i ha
      · rcases node_spec (hnode i (by omega) hiK) with he | ⟨p, b, t, hp, he, ht, htail, hn⟩
        · rw [he]; exact free_nil
        · have hu := ih p.val (by omega) p rfl (by omega)
          have hf := ih t.val (by omega) t rfl (by omega)
          rw [htail, he] at hf
          rw [he] at hn ⊢
          exact free_of_prefix_tail hu hf hn
  exact fun i hi => all i.val i rfl hi

theorem checkParent_congr {n : ℕ} {rows rows' : Fin n → Row n} (i : Fin n)
    (h : ∀ j : Fin n, j.val ≤ i.val → rows j = rows' j) :
    checkParent rows i = checkParent rows' i := by
  have hi : rows i = rows' i := h i (Nat.le_refl _)
  cases hpar : (rows' i).parent with
  | none => simp [checkParent, hi, hpar]
  | some pb =>
    obtain ⟨p, b⟩ := pb
    by_cases hp : p.val < i.val
    · simp [checkParent, hi, hpar, h p (Nat.le_of_lt hp)]
    · simp [checkParent, hi, hpar, hp]

theorem branch_congr {n : ℕ} {rows rows' : Fin n → Row n} (K : ℕ) (u : Word) (b : Bool) (e : Branch n)
    (h : ∀ j : Fin n, j.val < K → (rows j).word = (rows' j).word)
    (hl : ∀ j : Fin n, e = .live j → j.val < K) :
    SuffixTest.ShortCircuit.branch rows u b e = SuffixTest.ShortCircuit.branch rows' u b e := by
  cases e with
  | live j =>
    show decide ((rows j).word = u ++ [b]) = decide ((rows' j).word = u ++ [b])
    rw [h j (hl j rfl)]
  | cut w z => rfl
  | missing => rfl
end Zimin.F42.Z3Upto12
