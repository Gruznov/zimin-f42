import Zimin.Bridge
import Mathlib.Data.List.Range

namespace Zimin.Chunking
open Checker Bridge

/-- The check of a concatenation of two lists of records follows from the checks of the two lists. -/
theorem check_append {d0 d1 : Checker.Table} {cut : Values Bool} {xs ys : List Arc}
    (hx : check d0 d1 cut xs = true) (hy : check d0 d1 cut ys = true) :
    check d0 d1 cut (xs ++ ys) = true := by
  simp only [check, List.all_append, Bool.and_eq_true] at *
  exact ⟨hx.1, hx.2, hy.2⟩

/-- The identifiers of two adjacent intervals `[a, a+n)` and `[a+n, a+n+m)` join to the interval `[a, a+n+m)`. -/
theorem ids_append {xs ys : List Arc} {a n m : Nat}
    (hx : xs.map Arc.id = List.range' a n)
    (hy : ys.map Arc.id = List.range' (a+n) m) :
    (xs ++ ys).map Arc.id = List.range' a (n+m) := by
  rw [List.map_append, hx, hy, List.range'_append_1]

theorem length_of_ids {xs : List Arc} {a n : Nat}
    (hx : xs.map Arc.id = List.range' a n) : xs.length = n := by
  have h := congrArg List.length hx
  simpa using h

theorem ids_nodup {xs : List Arc} {a n : Nat}
    (hx : xs.map Arc.id = List.range' a n) : (xs.map Arc.id).Nodup := by
  rw [hx]
  exact List.nodup_range'

/-- Only omission contributions add. The common prices and boundary occur once. -/
theorem phi_from_totals (d : Checker.Table) (xs : List Arc) (a b : Nat)
    (priceTotal omissionTotal : Int)
    (hp : (List.ofFn (fun t : Fin d.price.size => d.price.get t.val)).sum = priceTotal)
    (ho : (xs.map (Bridge.omission d)).sum = omissionTotal) :
    Bridge.phi d xs a b = d.potential.get b - d.potential.get a + priceTotal + omissionTotal := by
  unfold Bridge.phi
  rw [hp, ho]

end Zimin.Chunking
