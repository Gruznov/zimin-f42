import Zimin.F42.BlockWalks.Basic

/-!
# Example 3.9 of the paper: the scan of `0¹⁴`

The first `Z₃`-instance met is `0⁷`; link `i` (zero-based `i = 0, …, 7`) is `⟨i, i, i + 7, 0⁷⟩` with advance `1`, and the
tail is `0⁶`. Identity (3.1) reads `14 = 8 · 1 + 6`. This is a check that the definitions describe the paper's scan.
-/

namespace Zimin.F42.BlockWalks
open Words

theorem instance3_length {z : Word} (h : Instance 3 z) : 7 ≤ z.length := by
  obtain ⟨v, c, ⟨v', c', hv', hc', rfl⟩, hc, rfl⟩ := h
  have h1 : 0 < v'.length := List.length_pos_iff.mpr hv'
  have h2 : 0 < c'.length := List.length_pos_iff.mpr hc'
  have h3 : 0 < c.length := List.length_pos_iff.mpr hc
  simp only [List.length_append]; omega

theorem free3_of_length {w : Word} (h : w.length ≤ 6) : Free 3 w := by
  rintro ⟨z, hz, hf⟩
  have := instance3_length hz; have := factor_length hf; omega

/-- The unary label `0⁷`. -/
abbrev z0 : Word := List.replicate 7 false

theorem z0_minimal : FactorMinimal3 z0 := by
  refine ⟨⟨List.replicate 3 false, [false], ⟨[false], [false], by simp [Instance], by simp, rfl⟩, by simp, rfl⟩, ?_⟩
  intro y _ hlt hy
  have := instance3_length hy; simp at hlt; omega

/-- The `i`-th link of a unary word. -/
def unaryLink (i : ℕ) : Link := ⟨i, i, i + 7, z0⟩

theorem seg_replicate (n a b : ℕ) : seg (List.replicate n false) a b = List.replicate (min b n - a) false := by
  simp only [seg, List.take_replicate, List.drop_replicate]

theorem unary_firstLink {n i : ℕ} (h : i + 7 ≤ n) : FirstLink (List.replicate n false) i (unaryLink i) := by
  have hseg : seg (List.replicate n false) i (i + 7) = z0 := by rw [seg_replicate]; congr 1; omega
  refine ⟨rfl, by simp [unaryLink]; omega, ?_, ?_, ?_, by simp [unaryLink]⟩
  · show Contains 3 (seg _ i (i + 7)); rw [hseg]; exact ⟨z0, z0_minimal.1, factor_refl _⟩
  · intro e he
    apply free3_of_length
    rw [seg_length, List.length_replicate]; simp [unaryLink] at he; omega
  · show ShortestSuffix3 (seg _ i (i + 7)) z0; rw [hseg]; exact minimal_self_shortest z0_minimal

theorem unary_scanFrom (n : ℕ) (h7 : 7 ≤ n) : ∀ k i, i + k = n - 6 →
    ScanFrom (List.replicate n false) i ((List.range' i k).map unaryLink) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    refine .stop (free3_of_length ?_)
    simp only [List.length_drop, List.length_replicate]; omega
  | succ k ih =>
    intro i hi
    rw [List.range'_succ, List.map_cons]
    exact .link (unary_firstLink (by omega)) (ih (i + 1) (by omega))

/-- The links of `0¹⁴`. -/
def unary14 : List Link := (List.range' 0 8).map unaryLink

/-- Example 3.9: the scan of `0¹⁴` has the eight links `⟨i, i, i + 7, 0⁷⟩`, all with advance `1`, and the tail `0⁶`. -/
theorem example_unary14 :
    IsScan (List.replicate 14 false) unary14 ∧ unary14.length = 8 ∧ unary14.map Link.adv = List.replicate 8 1 ∧
      tailWord (List.replicate 14 false) unary14 = List.replicate 6 false :=
  ⟨unary_scanFrom 14 (by omega) 8 0 rfl, rfl, rfl, rfl⟩

end Zimin.F42.BlockWalks
