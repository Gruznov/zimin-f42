import Zimin.F42.Semantics

/-! A threshold is the least length at which every binary word contains a contiguous non-erasing morphic image of the
pattern. The lower witness gives examples at every smaller length. Identifying the exact threshold additionally requires
the upper bound: every binary word of that length contains the pattern. -/
namespace Zimin.F42.Lower
open Words Zimin.F42

/-- Every binary word of *exactly* this length contains the specified morphic pattern. -/
def UnavoidableAt (k n : ℕ) : Prop :=
  ∀ w : Word, w.length = n → ∃ v, MorphicInstance k v ∧ Factor v w

def LeastUnavoidable (k n : ℕ) : Prop :=
  UnavoidableAt k n ∧ ∀ m, UnavoidableAt k m → n ≤ m

/-- `Free 4 w` (the recursive definition, used by the lemma on spaced occurrences) is equivalent to `MorphicFree 4 w`
(the definition by morphisms, used in `LowerGoal`). -/
theorem free4_iff_morphic (w : Word) : Free 4 w ↔ MorphicFree 4 w := by
  simp only [Free, Contains, MorphicFree, instance_iff_morphic 3]

theorem lowerGoal_of_free (h : ∃ w : Word, w.length = 18614 ∧ Free 4 w) : LowerGoal := by
  obtain ⟨w, hl, hf⟩ := h
  exact ⟨w, hl, (free4_iff_morphic w).mp hf⟩

/-- A prefix of the concrete witness realizes each smaller length, zero included. -/
theorem free_at_every_lower_length (lo : LowerGoal) (n : ℕ) (hn : n ≤ 18614) :
    ∃ w : Word, w.length = n ∧ MorphicFree 4 w := by
  obtain ⟨w, hl, hf⟩ := lo
  refine ⟨w.take n, by simp [hl, hn], ?_⟩
  exact (free4_iff_morphic _).mp (free_prefix ((free4_iff_morphic _).mpr hf) (List.take_prefix n w))

theorem first_unavoidable_of_bounds (lo : LowerGoal) (up : UpperGoal) :
    LeastUnavoidable 4 18615 := by
  constructor
  · intro w hl
    by_contra hf
    have hh := up w hf
    omega
  · intro m hm
    by_contra h
    obtain ⟨w, hl, hf⟩ := free_at_every_lower_length lo m (by omega)
    exact hf (hm w hl)

end Zimin.F42.Lower
