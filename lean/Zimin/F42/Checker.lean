import Zimin.F42.Semantics

namespace Zimin.F42
open Words

/-- `checkInstance n w` decides whether `w` is an instance of `Zₙ`: for `n ≥ 2`, `w = v ++ c ++ v` with `c` nonempty and
`v` an instance of `Zₙ₋₁`. -/
def checkInstance : ℕ → Word → Bool
  | 0, _ => false
  | 1, w => decide (w ≠ [])
  | n + 2, w => (List.range (w.length + 1)).any fun a =>
      let v := w.take a
      let c := (w.drop a).take (w.length - 2 * a)
      decide (c ≠ [] ∧ w = v ++ c ++ v) && checkInstance (n + 1) v

theorem checkInstance_iff (n : ℕ) (w : Word) : checkInstance n w = true ↔ Instance n w := by
  induction n using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases n with
    | zero => simp [checkInstance, Instance]
    | succ n =>
      cases n with
      | zero => simp [checkInstance, Instance]
      | succ n =>
        simp only [checkInstance, List.any_eq_true, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq]
        constructor
        · rintro ⟨a, _, ⟨hc, he⟩, hi⟩
          exact ⟨w.take a, (w.drop a).take (w.length - 2 * a),
            (ih (n + 1) (by omega) _).mp hi, hc, he⟩
        · rintro ⟨v, c, hi, hc, rfl⟩
          have hlen : (v ++ c ++ v).length - 2 * v.length = c.length := by
            simp only [List.length_append]; omega
          refine ⟨v.length, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · have hv : (v ++ c ++ v).take v.length = v := by
              rw [List.append_assoc, List.take_left]
            have hcv : ((v ++ c ++ v).drop v.length).take
                ((v ++ c ++ v).length - 2 * v.length) = c := by
              rw [hlen, List.append_assoc, List.drop_left, List.take_left]
            rw [hv, hcv]
            exact ⟨⟨hc, rfl⟩, (ih (n + 1) (by omega) v).mpr hi⟩

theorem strict_border {v c : Word} (hc : c ≠ []) :
    2 * v.length < (v ++ c ++ v).length := by
  have := List.length_pos_iff.mpr hc
  simp only [List.length_append]; omega

def checkSuffix (w : Word) : Bool := w.tails.any (checkInstance 3)

theorem checkSuffix_iff (w : Word) :
    checkSuffix w = true ↔ ∃ z, z <:+ w ∧ Instance 3 z := by
  simp [checkSuffix, checkInstance_iff]

theorem check_extension_iff {u : Word} (hu : Free 3 u) (b : Bool) :
    checkSuffix (u ++ [b]) = false ↔ Free 3 (u ++ [b]) := by
  rw [free_extension_iff hu, ← checkSuffix_iff]
  cases checkSuffix (u ++ [b]) <;> simp

/-- Three words `a`, `b`, `c`; `Witness.word` is the word `a b a c a b a`, an instance of Z₃ when the three are
nonempty (`checkWitness`). A cut branch stores one. -/
structure Witness where
  a : Word
  b : Word
  c : Word
  deriving DecidableEq, Repr

def Witness.word (h : Witness) : Word := h.a ++ h.b ++ h.a ++ h.c ++ h.a ++ h.b ++ h.a

def checkWitness (w : Word) (h : Witness) : Bool :=
  decide (h.a ≠ [] ∧ h.b ≠ [] ∧ h.c ≠ [] ∧ h.word <:+ w)

theorem witness_instance (h : Witness) (ha : h.a ≠ []) (hb : h.b ≠ [])
    (hc : h.c ≠ []) : Instance 3 h.word := by
  refine ⟨h.a ++ h.b ++ h.a, h.c, ⟨h.a, h.b, ha, hb, rfl⟩, hc, ?_⟩
  simp [Witness.word, List.append_assoc]

theorem checkWitness_sound {w : Word} {h : Witness} (hh : checkWitness w h = true) :
    Contains 3 w := by
  have hp : h.a ≠ [] ∧ h.b ≠ [] ∧ h.c ≠ [] ∧ h.word <:+ w := of_decide_eq_true hh
  exact ⟨h.word, witness_instance h hp.1 hp.2.1 hp.2.2.1,
    (factor_iff_infix _ _).mpr hp.2.2.2.isInfix⟩

def checkShortest (L z : Word) : Bool :=
  decide (z <:+ L) && checkInstance 3 z &&
    L.tails.all (fun y => !checkInstance 3 y || decide (z.length ≤ y.length))

theorem checkShortest_iff (L z : Word) :
    checkShortest L z = true ↔ ShortestSuffix3 L z := by
  classical
  have hn (y : Word) : (!checkInstance 3 y) = true ↔ ¬ Instance 3 y := by
    rw [← checkInstance_iff]; cases checkInstance 3 y <;> simp
  simp only [checkShortest, Bool.and_eq_true, decide_eq_true_eq, checkInstance_iff,
    List.all_eq_true, List.mem_tails, Bool.or_eq_true, hn]
  simp only [ShortestSuffix3]
  constructor
  · rintro ⟨⟨hs, hi⟩, hm⟩
    exact ⟨hs, hi, fun y hy hi => (hm y hy).resolve_left (not_not.mpr hi)⟩
  · rintro ⟨hs, hi, hm⟩
    refine ⟨⟨hs, hi⟩, ?_⟩
    intro y hy
    by_cases hi : Instance 3 y
    · exact Or.inr (hm y hy hi)
    · exact Or.inl hi

end Zimin.F42
