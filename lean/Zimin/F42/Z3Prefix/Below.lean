import Zimin.F42.Z3Core.Adapter

/-!
# Z3Prefix — restricted strong induction and interval lemmas (no data)

* `nodes_free_below K`: if `node` holds for every ID below `K`, then the word of every
  ID below `K` is free. It is the induction of `Z3Core.nodes_free`, restricted to
  `[0, K)`; it never leaves that interval because `node` itself requires parent < i and tail < i
  (`node_spec`). Nothing is assumed about IDs at or above `K`.
* `Good rows tails a b`: `node` holds on every ID in `[a, b)`; `good_trans` glues adjacent
  intervals, `good_nodes` reads off `[0, K)`, `node_of_mem` reads one listed ID from `nodeChecks`.

Imports only `Z3Core.Adapter`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix
open Words Z3Core

theorem nodes_free_below {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)} (K : ℕ)
    (h : ∀ i : Fin n, i.val < K → node rows tails i = true) :
    ∀ i : Fin n, i.val < K → Words.Free 3 (rows i).word := by
  have all : ∀ k, ∀ i : Fin n, i.val = k → i.val < K → Words.Free 3 (rows i).word := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik hiK
      rcases node_spec (h i hiK) with he | ⟨p, b, t, hp, he, ht, htail, hn⟩
      · rw [he]; exact free_nil
      · have hu := ih p.val (by omega) p rfl (by omega)
        have hf := ih t.val (by omega) t rfl (by omega)
        rw [htail, he] at hf
        rw [he] at hn ⊢
        exact free_of_prefix_tail hu hf hn
  exact fun i hi => all i.val i rfl hi

/-- `node` holds on every ID in `[a, b)`. -/
def Good {n : ℕ} (rows : Fin n → Row n) (tails : Fin n → Option (Fin n)) (a b : ℕ) : Prop :=
  ∀ i : Fin n, a ≤ i.val → i.val < b → node rows tails i = true

theorem good_trans {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)} {a b c : ℕ}
    (h1 : Good rows tails a b) (h2 : Good rows tails b c) : Good rows tails a c := by
  intro i ha hc
  by_cases hb : i.val < b
  · exact h1 i ha hb
  · exact h2 i (by omega) hc

theorem good_nodes {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)} {K : ℕ}
    (h : Good rows tails 0 K) : ∀ i : Fin n, i.val < K → node rows tails i = true :=
  fun i hi => h i (Nat.zero_le _) hi

theorem node_of_mem {n : ℕ} {rows : Fin n → Row n} {tails : Fin n → Option (Fin n)}
    {ids : List (Fin n)} (h : nodeChecks rows tails ids = true) {i : Fin n} (hi : i ∈ ids) :
    node rows tails i = true :=
  List.all_eq_true.mp h i hi
end Zimin.F42.Z3Prefix
