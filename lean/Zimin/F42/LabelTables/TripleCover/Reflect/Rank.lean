import Zimin.F42.LabelTables.TripleCover.Reflect.Semantics
import Zimin.F42.LabelDictionary.Dictionary

namespace Zimin.F42.LabelTables.TripleCover.Reflect
open Words
open LabelDictionary (labelOf)

private theorem rank_exists (i : Fin 3502) : ∃ j : Fin 3502, labelOf j = flipWord (labelOf i) := by
  obtain ⟨j, hj, _⟩ := LabelDictionary.labelOf_covers _ (minimal_flip (LabelDictionary.labelOf_minimal i))
  exact ⟨j, hj⟩

noncomputable def mirrorRank (i : Fin 3502) : Fin 3502 := Classical.choose (rank_exists i)

theorem rank_word (i : Fin 3502) : labelOf (mirrorRank i) = flipWord (labelOf i) :=
  Classical.choose_spec (rank_exists i)

theorem rank_invol (i : Fin 3502) : mirrorRank (mirrorRank i) = i := by
  apply LabelDictionary.labelOf_injective
  rw [rank_word (mirrorRank i), rank_word i, double_flip]

theorem rank_changes (i : Fin 3502) : mirrorRank i ≠ i := by
  intro h
  have eqw := rank_word i
  rw [h] at eqw
  exact flip_ne_self (instance_nonempty (n := 2) (LabelDictionary.labelOf_minimal i).1) eqw.symm

theorem rank_triple (a b : Fin 3502) (d : ℕ) :
    Triple (labelOf (mirrorRank a)) (labelOf (mirrorRank b)) d ↔ Triple (labelOf a) (labelOf b) d := by
  rw [rank_word a, rank_word b]
  exact triple_flip _ _ _

/-- Invalid natural-number inputs are fixed. Valid source and destination
ranks are reflected independently; the shift is unchanged. -/
noncomputable def rankNat (n : ℕ) : ℕ :=
  if h : n < 3502 then (mirrorRank ⟨n, h⟩).val else n

theorem rankNat_fin (i : Fin 3502) : rankNat i.val = (mirrorRank i).val := by
  simp only [rankNat, dif_pos i.isLt]

theorem rankNat_invol (n : ℕ) : rankNat (rankNat n) = n := by
  by_cases h : n < 3502
  · let i : Fin 3502 := ⟨n, h⟩
    change rankNat (rankNat i.val) = i.val
    rw [rankNat_fin i, rankNat_fin (mirrorRank i), rank_invol]
  · simp only [rankNat, dif_neg h]

noncomputable def mirrorKey (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (rankNat x.1, rankNat x.2.1, x.2.2)

theorem key_invol (x : ℕ × ℕ × ℕ) : mirrorKey (mirrorKey x) = x := by
  rcases x with ⟨a, b, d⟩
  simp only [mirrorKey, rankNat_invol]

/-- Definitionally the genuine-key premise of the finite half-cover module. -/
abbrev Actual (x : ℕ × ℕ × ℕ) : Prop :=
  ∃ a b : Fin 3502, a.val = x.1 ∧ b.val = x.2.1 ∧ Triple (labelOf a) (labelOf b) x.2.2

theorem key_reflect (x : ℕ × ℕ × ℕ) (hx : Actual x) : Actual (mirrorKey x) := by
  obtain ⟨a, b, ha, hb, ht⟩ := hx
  refine ⟨mirrorRank a, mirrorRank b, ?_, ?_, (rank_triple a b _).mpr ht⟩
  · change (mirrorRank a).val = rankNat x.1
    rw [← ha, rankNat_fin]
  · change (mirrorRank b).val = rankNat x.2.1
    rw [← hb, rankNat_fin]

/-- A genuine shift is bounded before any reference to the numerical table:
its boundary word is a Z₃-free parent of length at most 28 plus one letter. -/
theorem shift_lt64 {y z : Word} {d : ℕ} (ht : Triple y z d) : d < 64 := by
  obtain ⟨_, B, hB, _, hd, _, _⟩ := ht
  obtain ⟨u, c, he, hu, _⟩ := hB
  have parent_bound : u.length ≤ 28 := by
    by_contra hl
    exact hu (Z3Tree.FullTree.unavoidable29 u (by omega))
  rw [he, List.length_append, List.length_singleton] at hd
  omega

theorem key_shift_lt64 (x : ℕ × ℕ × ℕ) (hx : Actual x) : x.2.2 < 64 := by
  obtain ⟨a, b, _, _, ht⟩ := hx
  exact shift_lt64 ht

theorem first_rank_changes : mirrorRank (0 : Fin 3502) ≠ 0 :=
  rank_changes 0
end Zimin.F42.LabelTables.TripleCover.Reflect
