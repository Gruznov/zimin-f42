import Zimin.Chunking
import Zimin.Data.Tables

namespace Zimin.GraphCheck
open Zimin.Checker Zimin.Bridge Zimin.Chunking

/-- The summary of a list of records: `check` passes, and the two omission totals have the given values. -/
structure Summary (xs : List Arc) (v0 v1 : Int) : Prop where
  accepted : check Zimin.Data.d0 Zimin.Data.d1 Zimin.Data.cut xs = true
  omission0 : (xs.map (Zimin.Bridge.omission Zimin.Data.d0)).sum = v0
  omission1 : (xs.map (Zimin.Bridge.omission Zimin.Data.d1)).sum = v1

/-- The summaries of two lists join to the summary of their concatenation; the totals add. -/
theorem Summary.append (xs ys : List Arc) {a0 a1 b0 b1 : Int}
    (hx : Summary xs a0 a1) (hy : Summary ys b0 b1) :
    Summary (xs ++ ys) (a0 + b0) (a1 + b1) := by
  refine ⟨check_append (d0 := Zimin.Data.d0) (d1 := Zimin.Data.d1)
    (cut := Zimin.Data.cut) (xs := xs) (ys := ys) hx.accepted hy.accepted, ?_, ?_⟩
  · rw [List.map_append, List.sum_append, hx.omission0, hy.omission0]
  · rw [List.map_append, List.sum_append, hx.omission1, hy.omission1]

end Zimin.GraphCheck
