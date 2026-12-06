import Zimin.F42.LabelTables.Defs

/-!
# Label data — Glue: joining checks made in parts

Three general lemmas, no data. `all_range'_append`: a pass over
`List.range' s (m + n)` from the passes over its two consecutive pieces (`List.range'_append_1` of the Lean core and
`all_app` of `Defs`). `zipAll_append`: `zipAll` over two concatenations from `zipAll` over the pieces, when the first
pieces have equal lengths. `zipAll_node`: the same for the triples held by a node of a `TTree` (`cont` of a node is the
concatenation of `cont` of its children). The modules of `RFamily` and `WBundle` use them to join theorems proved by
`decide +kernel` on parts.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables

/-- A pass over `List.range' s (m + n)` from the passes over `List.range' s m` and `List.range' (s + m) n`. -/
theorem all_range'_append {f : ℕ → Bool} {s m n : ℕ} (h₁ : (List.range' s m).all f = true)
    (h₂ : (List.range' (s + m) n).all f = true) : (List.range' s (m + n)).all f = true := by
  rw [← List.range'_append_1]
  exact all_app h₁ h₂

/-- `zipAll` over `xs ++ ys` and `rs ++ ss` from `zipAll` over the pieces, when `xs` and `rs` have the same length. -/
theorem zipAll_append {α β : Type} {f : β → α → Bool} : ∀ (xs ys : List β) (rs ss : List α),
    xs.length = rs.length → zipAll f xs rs = true → zipAll f ys ss = true → zipAll f (xs ++ ys) (rs ++ ss) = true
  | [], _, [], _, _, _, h => by simpa using h
  | [], _, _ :: _, _, hn, _, _ => by rw [List.length_nil, List.length_cons] at hn; omega
  | _ :: _, _, [], _, hn, _, _ => by rw [List.length_cons, List.length_nil] at hn; omega
  | x :: xs, ys, r :: rs, ss, hn, h₁, h₂ => by
    rw [List.length_cons, List.length_cons] at hn
    simp only [List.cons_append, zipAll, Bool.and_eq_true] at h₁ ⊢
    exact ⟨h₁.1, zipAll_append xs ys rs ss (by omega) h₁.2 h₂⟩

/-- `zipAll` over the triples of a node from `zipAll` over the triples of its children. -/
theorem zipAll_node {α : Type} {f : ℕ × ℕ × ℕ → α → Bool} {k : ℕ} {l r : TTree} {rs ss : List α}
    (hn : l.cont.length = rs.length) (hl : zipAll f l.cont rs = true) (hr : zipAll f r.cont ss = true) :
    zipAll f (TTree.node k l r).cont (rs ++ ss) = true := by
  simp only [TTree.cont]
  exact zipAll_append l.cont r.cont rs ss hn hl hr

end Zimin.F42.LabelTables
