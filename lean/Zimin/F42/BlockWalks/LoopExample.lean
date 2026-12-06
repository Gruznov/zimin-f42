import Zimin.F42.BlockWalks.Loop
import Zimin.F42.BlockWalks.Example

/-!
# The loops of the unary label `0⁷`

`Dist(0⁷) = {1, …, 7}`. For `d` in it, `Y_d(0⁷) = 0^{d+7}`, the scan of `♭Y = 0^{d+6}` has the `d` links
`⟨i, i, i + 7, 0⁷⟩` (Example 3.9), the last of them occupies the paper's `[d+1, d+7]`, and
`Loop(0⁷, d) = ((0⁷, 0⁷, 1), …, (0⁷, 0⁷, 1))` with `d` triples. For `d ≥ 2` a triple other than the last leads to `0⁷`,
so `Ret(0⁷) = {1}` (Remark 4.5). This is a check that the definitions describe the paper's loops.
-/

namespace Zimin.F42.BlockWalks
open Words

theorem dist_z0 {d : ℕ} (h1 : 1 ≤ d) (h7 : d ≤ 7) : Dist z0 d := by
  by_cases h : d = 7
  · exact Or.inr (by simp [h])
  · refine Or.inl ⟨h1, by simp; omega, fun i hi => ?_⟩
    simp only [List.length_replicate] at hi
    rw [List.getElem?_replicate, List.getElem?_replicate, if_pos (by omega), if_pos hi]

theorem loopWord_z0_tail (d : ℕ) (h7 : d ≤ 7) : (loopWord z0 d).tail = List.replicate (d + 6) false := by
  rw [loopWord, List.take_replicate, Nat.min_eq_left h7, List.replicate_append_replicate,
    show d + 7 = d + 6 + 1 by omega, List.replicate_succ, List.tail_cons]

theorem chainTriples_unary (i n : ℕ) :
    chainTriples z0 ((List.range' i n).map unaryLink) = List.replicate n (z0, z0, 1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e1 : (unaryLink i).z = z0 := rfl
    have e2 : (unaryLink i).adv = 1 := by simp [unaryLink, Link.adv]
    rw [List.range'_succ, List.map_cons, chainTriples, e1, e2, ih, List.replicate_succ]

/-- `Loop(0⁷, d)` consists of `d` triples `(0⁷, 0⁷, 1)`, for `1 ≤ d ≤ 7`. -/
theorem example_loop_z0 {d : ℕ} (h1 : 1 ≤ d) (h7 : d ≤ 7) :
    Dist z0 d ∧ IsLoop z0 d (List.replicate d (z0, z0, 1)) := by
  have hd := dist_z0 h1 h7
  have hscan : IsScan (loopWord z0 d).tail ((List.range' 0 d).map unaryLink) := by
    rw [loopWord_z0_tail d h7]; exact unary_scanFrom (d + 6) (by omega) d 0 (by omega)
  have hlen : ((List.range' 0 d).map unaryLink).length = d := by simp
  refine ⟨hd, z0_minimal, hd, _, d - 1, by omega, hscan, ?_, ?_, ?_⟩
  · simp [unaryLink]; omega
  · simp [unaryLink]; omega
  · rw [Nat.sub_add_cancel h1, List.take_of_length_le (le_of_eq hlen), chainTriples_unary]

end Zimin.F42.BlockWalks
