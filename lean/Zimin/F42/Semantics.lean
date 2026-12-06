import Zimin.Words
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Find

namespace Zimin.F42
open Words

def Boundary3 (L : Word) : Prop :=
  ∃ u b, L = u ++ [b] ∧ Free 3 u ∧ Contains 3 L

/-- Proper means strictly shorter; `proper_factor_iff` relates this to inequality. -/
def FactorMinimal3 (z : Word) : Prop :=
  Instance 3 z ∧ ∀ y, Factor y z → y.length < z.length → ¬ Instance 3 y

def ShortestSuffix3 (L z : Word) : Prop :=
  z <:+ L ∧ Instance 3 z ∧ ∀ y, y <:+ L → Instance 3 y → z.length ≤ y.length

theorem factor_iff_infix (v w : Word) : Factor v w ↔ v <:+: w := by
  constructor <;> rintro ⟨a, b, h⟩ <;> exact ⟨a, b, h.symm⟩

theorem factor_refl (w : Word) : Factor w w := ⟨[], [], by simp⟩

theorem factor_trans {u v w : Word} (h : Factor u v) (k : Factor v w) :
    Factor u w := (factor_iff_infix _ _).mpr
      (((factor_iff_infix _ _).mp h).trans ((factor_iff_infix _ _).mp k))

theorem factor_length {v w : Word} (h : Factor v w) : v.length ≤ w.length :=
  ((factor_iff_infix _ _).mp h).length_le

theorem proper_factor_iff {v w : Word} (h : Factor v w) :
    v.length < w.length ↔ v ≠ w := by
  constructor
  · intro h e; subst v; omega
  · intro hnq
    have hl := factor_length h
    have hn := ((factor_iff_infix _ _).mp ‹Factor v w›).eq_of_length
    by_contra q
    exact hnq (hn (by omega))

theorem free_factor {n : ℕ} {v w : Word} (hw : Free n w) (hv : Factor v w) : Free n v := by
  rintro ⟨z, hz, h⟩
  exact hw ⟨z, hz, factor_trans h hv⟩

theorem free_prefix {n : ℕ} {v w : Word} (hw : Free n w) (hv : v <+: w) : Free n v :=
  free_factor hw ((factor_iff_infix _ _).mpr hv.isInfix)

theorem free_iff_morphic (w : Word) : Free 3 w ↔ MorphicFree 3 w := by
  simp only [Free, Contains, MorphicFree, instance_iff_morphic 2]

theorem instance_nonempty {n : ℕ} {w : Word} (h : Instance (n + 1) w) : w ≠ [] := by
  cases n with
  | zero => exact h
  | succ n =>
    rcases h with ⟨v, c, _, hc, rfl⟩
    intro he
    have hl := congrArg List.length he
    have hp := List.length_pos_iff.mpr hc
    simp only [List.length_append, List.length_nil] at hl
    omega

theorem free_nil : Free 3 [] := by
  rintro ⟨z, hz, hf⟩
  have : z = [] := List.length_eq_zero.mp (by have := factor_length hf; simpa using this)
  exact instance_nonempty hz this

theorem free_extension_iff {u : Word} (hu : Free 3 u) (b : Bool) :
    Free 3 (u ++ [b]) ↔ ¬ ∃ z, z <:+ u ++ [b] ∧ Instance 3 z := by
  constructor
  · intro h ⟨z, hs, hz⟩
    exact h ⟨z, hz, (factor_iff_infix _ _).mpr hs.isInfix⟩
  · intro h ⟨z, hz, hf⟩
    rcases List.infix_concat_iff.mp ((factor_iff_infix _ _).mp hf) with hs | hp
    · exact h ⟨z, hs, hz⟩
    · exact hu ⟨z, hz, (factor_iff_infix _ _).mpr hp⟩

/-- A list `S` that holds the empty word and, with each of its words `u`, each extension `u ++ [b]` that does not
contain Z₃, holds every Z₃-free word. No bound on the length of the words is assumed. -/
theorem closure_complete (S : List Word) (root : [] ∈ S)
    (closed : ∀ u ∈ S, ∀ b : Bool, u ++ [b] ∈ S ∨ Contains 3 (u ++ [b])) :
    ∀ w : Word, Free 3 w → w ∈ S := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ => root
  | append_singleton u b ih =>
    intro h
    have hu : Free 3 u := free_prefix h ⟨[b], rfl⟩
    exact (closed u (ih hu) b).resolve_right h

theorem closure_exact (S : List Word) (root : [] ∈ S)
    (closed : ∀ u ∈ S, ∀ b : Bool, u ++ [b] ∈ S ∨ Contains 3 (u ++ [b]))
    (sound : ∀ w ∈ S, Free 3 w) (w : Word) : Free 3 w ↔ w ∈ S :=
  ⟨closure_complete S root closed w, sound w⟩

theorem boundary_factor_suffix {L z : Word} (hL : Boundary3 L)
    (hz : Instance 3 z) (hf : Factor z L) : z <:+ L := by
  rcases hL with ⟨u, b, rfl, hu, _⟩
  exact (List.infix_concat_iff.mp ((factor_iff_infix _ _).mp hf)).resolve_right
    (fun h => hu ⟨z, hz, (factor_iff_infix _ _).mpr h⟩)

theorem shortest_unique {L x y : Word} (hx : ShortestSuffix3 L x)
    (hy : ShortestSuffix3 L y) : x = y := by
  have hxy := hx.2.2 y hy.1 hy.2.1
  have hyx := hy.2.2 x hx.1 hx.2.1
  exact (List.suffix_of_suffix_length_le hx.1 hy.1 hxy).eq_of_length (by omega)

theorem boundary_shortest_exists {L : Word} (hL : Boundary3 L) :
    ∃ z, ShortestSuffix3 L z := by
  classical
  obtain ⟨v, hv, hf⟩ := hL.choose_spec.choose_spec.2.2
  have ex : ∃ n, ∃ z : Word, z.length = n ∧ z <:+ L ∧ Instance 3 z :=
    ⟨v.length, v, rfl, boundary_factor_suffix hL hv hf, hv⟩
  obtain ⟨z, hn, hs, hz⟩ := Nat.find_spec ex
  refine ⟨z, hs, hz, ?_⟩
  intro y hy hi
  rw [hn]
  exact Nat.find_min' ex ⟨y, rfl, hy, hi⟩

theorem boundary_shortest_minimal {L z : Word} (hL : Boundary3 L)
    (hz : ShortestSuffix3 L z) : FactorMinimal3 z := by
  refine ⟨hz.2.1, ?_⟩
  intro y hy hlt hi
  have hf : Factor y L := factor_trans hy ((factor_iff_infix _ _).mpr hz.1.isInfix)
  have hle := hz.2.2 y (boundary_factor_suffix hL hi hf) hi
  omega

theorem minimal_boundary {z : Word} (hz : FactorMinimal3 z) : Boundary3 z := by
  induction z using List.reverseRecOn with
  | nil => exact False.elim (instance_nonempty hz.1 rfl)
  | append_singleton u b _ =>
    refine ⟨u, b, rfl, ?_, u ++ [b], hz.1, factor_refl _⟩
    rintro ⟨y, hi, hf⟩
    have hy := factor_length hf
    have hp : Factor u (u ++ [b]) := ⟨[], [b], by simp⟩
    exact hz.2 y (factor_trans hf hp) (by simp only [List.length_append, List.length_singleton]; omega) hi

theorem minimal_self_shortest {z : Word} (hz : FactorMinimal3 z) : ShortestSuffix3 z z := by
  refine ⟨List.suffix_rfl, hz.1, ?_⟩
  intro y hy hi
  by_contra h
  exact hz.2 y ((factor_iff_infix _ _).mpr hy.isInfix) (by omega) hi

theorem instance_has_minimal {w : Word} (hw : Instance 3 w) :
    ∃ z, FactorMinimal3 z ∧ Factor z w := by
  classical
  have ex : ∃ n, ∃ z : Word, z.length = n ∧ Instance 3 z ∧ Factor z w :=
    ⟨w.length, w, rfl, hw, factor_refl _⟩
  obtain ⟨z, hn, hi, hf⟩ := Nat.find_spec ex
  refine ⟨z, ⟨hi, ?_⟩, hf⟩
  intro y hy hlt hiy
  have hle := Nat.find_min' ex ⟨y, rfl, hiy, factor_trans hy hf⟩
  omega

theorem contains_iff_minimal (w : Word) :
    Contains 3 w ↔ ∃ z, FactorMinimal3 z ∧ Factor z w := by
  constructor
  · rintro ⟨v, hv, hf⟩
    obtain ⟨z, hz, hzf⟩ := instance_has_minimal hv
    exact ⟨z, hz, factor_trans hzf hf⟩
  · rintro ⟨z, hz, hf⟩; exact ⟨z, hz.1, hf⟩

/-- Exact boundary pairs induce exactly all minimal labels, with no finite-length assumption. -/
theorem labels_exact (entries : List (Word × Word))
    (he : ∀ L z, (L, z) ∈ entries ↔ Boundary3 L ∧ ShortestSuffix3 L z) (z : Word) :
    z ∈ entries.map Prod.snd ↔ FactorMinimal3 z := by
  constructor
  · intro h
    obtain ⟨⟨L, y⟩, hp, rfl⟩ := List.mem_map.mp h
    exact boundary_shortest_minimal (he L y |>.mp hp).1 (he L y |>.mp hp).2
  · intro h
    exact List.mem_map.mpr ⟨(z, z), (he z z).mpr ⟨minimal_boundary h, minimal_self_shortest h⟩, rfl⟩

theorem contains_iff_labels (labels : List Word)
    (hl : ∀ z, z ∈ labels ↔ FactorMinimal3 z) (w : Word) :
    Contains 3 w ↔ ∃ z ∈ labels, Factor z w := by
  rw [contains_iff_minimal]
  simp only [hl]

end Zimin.F42
