import Zimin.F42.BlockCatalogue.UpperReflect

namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

abbrev Dists := List (ℕ × List NTri)

/-- Literals for faster computation are checked against the true return lookup
at every rank the streaming search is allowed to visit. -/
def linkedReturns (A : List ℕ) (global localRT : ℕ → Dists) : Bool :=
  A.all fun i => decide (i < 3502 ∧ global i = localRT i)

theorem local_complete (N : Numbering) (A : List ℕ) (global localRT : ℕ → Dists)
    (hR : RetCompleteOn N (List.range 3502) global) (hc : linkedReturns A global localRT = true) :
    RetCompleteOn N A localRT := by
  intro i hi d T hd hT
  obtain ⟨hl,he⟩ := of_decide_eq_true ((List.all_eq_true.mp hc) i hi)
  rw [← he]
  exact hR i (List.mem_range.mpr hl) d T hd hT

/-- The exact reflected row is a decidable sufficient certificate for MirrorRow. -/
def reflectRow (r : Row) : Row :=
  ⟨flipRank r.src, 3502 + flipRank (r.dst - 3502), r.weight, (r.labels.map flipRank).reverse⟩

theorem reflectRow_rel (r : Row) : MirrorRow r (reflectRow r) := by
  refine ⟨rfl, by simp [reflectRow], ?_, Int.le_refl _⟩
  intro j
  simp [reflectRow, eq_comm]

theorem reflectRow_reached (rows actual : List Row) (hc : rows.all (fun r => actual.contains (reflectRow r)) = true) :
    ∀ r ∈ rows, ∃ q ∈ actual, MirrorRow r q := by
  intro r hr
  have h := (List.all_eq_true.mp hc) r hr
  exact ⟨reflectRow r, List.contains_iff_mem.mp h, reflectRow_rel r⟩

theorem mem_slice {α : Type} {rows page : List α} {a : α} {lo n : ℕ}
    (he : rows = (page.drop lo).take n) (ha : a ∈ rows) : a ∈ page := by
  rw [he] at ha
  have hd := List.mem_of_mem_take ha
  exact (List.drop_sublist lo page).subset hd

end Zimin.F42.BlockCatalogue.FastCover
