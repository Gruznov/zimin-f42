import Zimin.F42.BlockWalks.Basic

/-!
# Spaced occurrences (paper, Lemma 2.5 for `n = 3`)

A word contains `Z₄` exactly when some minimal `Z₃`-instance (`FactorMinimal3`, the set `𝓜₃`) occurs in it twice with a
gap: at zero-based positions `p < p'` with `p' - p ≥ |z| + 1`. Lemma 4.2(a) uses the direction "no spaced occurrence ⇒
`Z₄`-free".
-/

namespace Zimin.F42.BlockWalks
open Words

theorem exists_minimal_factor_aux (n : ℕ) :
    ∀ v : Word, v.length ≤ n → Instance 3 v → ∃ z, Factor z v ∧ FactorMinimal3 z := by
  induction n with
  | zero => intro v hn hv; have := instance3_length_pos hv; omega
  | succ n ih =>
    intro v hn hv
    by_cases hex : ∃ y, Factor y v ∧ y.length < v.length ∧ Instance 3 y
    · obtain ⟨y, hy, hlt, hyi⟩ := hex
      obtain ⟨z, hz, hzm⟩ := ih y (by omega) hyi
      exact ⟨z, factor_trans hz hy, hzm⟩
    · exact ⟨v, factor_refl v, hv, fun y hy hlt hyi => hex ⟨y, hy, hlt, hyi⟩⟩

/-- A shortest factor of a `Z₃`-instance that is a `Z₃`-instance is minimal. -/
theorem exists_minimal_factor {v : Word} (hv : Instance 3 v) : ∃ z, Factor z v ∧ FactorMinimal3 z :=
  exists_minimal_factor_aux v.length v le_rfl hv

theorem occursAt_append (x z y : Word) : OccursAt z (x ++ z ++ y) x.length :=
  ⟨by simp only [List.length_append]; omega, y, by simp⟩

/-- Lemma 2.5 for `n = 3`: a word contains `Z₄` if and only if some `z ∈ 𝓜₃` occurs in it at two positions `p < p'` with
`p' - p ≥ |z| + 1`. -/
theorem contains4_iff_spaced {w : Word} :
    Contains 4 w ↔ ∃ z p p', FactorMinimal3 z ∧ OccursAt z w p ∧ OccursAt z w p' ∧ p + z.length + 1 ≤ p' := by
  constructor
  · rintro ⟨u, ⟨v, c, hv, hc, rfl⟩, a, b, rfl⟩
    obtain ⟨z, ⟨x, y, rfl⟩, hz⟩ := exists_minimal_factor hv
    have hcl : 0 < c.length := List.length_pos_iff.mpr hc
    refine ⟨z, (a ++ x).length, (a ++ x ++ z ++ y ++ c ++ x).length, hz, ?_, ?_, ?_⟩
    · simpa only [List.append_assoc] using occursAt_append (a ++ x) z (y ++ c ++ (x ++ z ++ y) ++ b)
    · simpa only [List.append_assoc] using occursAt_append (a ++ x ++ z ++ y ++ c ++ x) z (y ++ b)
    · simp only [List.length_append]; omega
  · rintro ⟨z, p, p', hz, hp, hp', hgap⟩
    exact window 2 hz.1 hp hp' (by omega)

end Zimin.F42.BlockWalks
