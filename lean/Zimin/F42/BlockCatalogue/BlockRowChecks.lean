import Zimin.F42.LabelGraph.Basic
import Mathlib.Data.List.Chain

namespace Zimin.F42.BlockCatalogue
open Zimin.F42.LabelGraph

def RowLt (r s : LabelGraph.Row) : Prop :=
  r.src < s.src ∨ (r.src = s.src ∧
    (r.dst < s.dst ∨ (r.dst = s.dst ∧ List.Lex (· < ·) r.labels s.labels)))

instance (r s : LabelGraph.Row) : Decidable (RowLt r s) := by
  unfold RowLt
  infer_instance

/-- The properties that survive concatenation at an ordered boundary. -/
structure RowSpan (rs : List LabelGraph.Row) (first last : LabelGraph.Row) : Prop where
  head : rs.head? = some first
  tail : rs.getLast? = some last
  order : rs.Chain' RowLt
  labels : ∀ r ∈ rs, r.labels.Chain' (· < ·)
  nonneg : ∀ r ∈ rs, (0 : Int) ≤ r.weight

theorem RowSpan.append {xs ys : List LabelGraph.Row} {a b c d : LabelGraph.Row}
    (hx : RowSpan xs a b) (hy : RowSpan ys c d) (hbc : RowLt b c) : RowSpan (xs ++ ys) a d := by
  refine ⟨by simp [List.head?_append, hx.head], by simp [List.getLast?_append, hy.tail],
    List.chain'_append.mpr ⟨hx.order, hy.order, ?_⟩, ?_, ?_⟩
  · simpa [hx.tail, hy.head] using hbc
  · intro r hr
    exact (List.mem_append.mp hr).elim (hx.labels r) (hy.labels r)
  · intro r hr
    exact (List.mem_append.mp hr).elim (hx.nonneg r) (hy.nonneg r)

def rowChecks (rs : List LabelGraph.Row) (a b : LabelGraph.Row) : Bool :=
  decide (rs.head? = some a) && decide (rs.getLast? = some b) &&
  decide (rs.Chain' RowLt) && rs.all (fun r => decide (r.labels.Chain' (· < ·) ∧ (0 : Int) ≤ r.weight))

theorem span_of_check {rs : List LabelGraph.Row} {a b : LabelGraph.Row}
    (h : rowChecks rs a b = true) : RowSpan rs a b := by
  simp only [rowChecks, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun r hr => (h.2 r hr).1, fun r hr => (h.2 r hr).2⟩

end Zimin.F42.BlockCatalogue
