import Mathlib.Data.List.TakeDrop
import Lean.Elab.Tactic.Omega

namespace Zimin.Words
abbrev Word := List Bool

/-- A contiguous occurrence, at a zero-based position. -/
def OccursAt (v w : Word) (p : ℕ) : Prop :=
  p ≤ w.length ∧ ∃ tail, w.drop p = v ++ tail

def Factor (v w : Word) : Prop := ∃ a b, w = a ++ v ++ b

/-- Recursive semantics; equivalence to morphic semantics is proved below. -/
def Instance : ℕ → Word → Prop
  | 0, _ => False
  | 1, v => v ≠ []
  | n + 2, w => ∃ v c, Instance (n + 1) v ∧ c ≠ [] ∧ w = v ++ c ++ v

def Contains (n : ℕ) (w : Word) : Prop := ∃ v, Instance n v ∧ Factor v w
def Free (n : ℕ) (w : Word) : Prop := ¬ Contains n w

def zimin : ℕ → List ℕ
  | 0 => []
  | n + 1 => zimin n ++ [n] ++ zimin n

def MorphicInstance (n : ℕ) (w : Word) : Prop :=
  ∃ h : ℕ → Word, (∀ i < n, h i ≠ []) ∧ (zimin n).flatMap h = w

theorem morphism_congr (n : ℕ) (h g : ℕ → Word) (eq : ∀ i < n, h i = g i) :
    (zimin n).flatMap h = (zimin n).flatMap g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [zimin, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [ih (fun i hi => eq i (by omega)), eq n (by omega)]

theorem morphic_recursive (n : ℕ) (w : Word) :
    MorphicInstance (n+2) w ↔
      ∃ v c, MorphicInstance (n+1) v ∧ c ≠ [] ∧ w = v ++ c ++ v := by
  constructor
  · rintro ⟨h, hn, he⟩
    refine ⟨(zimin (n+1)).flatMap h, h (n+1), ⟨h, ?_, rfl⟩, hn _ (by omega), ?_⟩
    · intro i hi; exact hn i (by omega)
    · simpa [zimin, List.append_assoc] using he.symm
  · rintro ⟨v, c, ⟨h, hn, he⟩, hc, rfl⟩
    let g : ℕ → Word := fun i => if i = n+1 then c else h i
    have hg : (zimin (n+1)).flatMap g = v :=
      (morphism_congr (n+1) g h (fun i hi => by simp [g, show i ≠ n+1 by omega])).trans he
    refine ⟨g, ?_, ?_⟩
    · intro i hi
      by_cases hh : i = n+1
      · simp [g, hh, hc]
      · simpa [g, hh] using hn i (by omega)
    · change ((zimin (n+1) ++ [n+1]) ++ zimin (n+1)).flatMap g = _
      simpa only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, hg] using congrArg (fun c => v ++ c ++ v) (show g (n+1) = c by simp [g])

theorem instance_iff_morphic (n : ℕ) (w : Word) :
    Instance (n+1) w ↔ MorphicInstance (n+1) w := by
  induction n generalizing w with
  | zero =>
    change (w ≠ []) ↔ MorphicInstance 1 w
    constructor
    · intro hw
      exact ⟨fun _ => w, fun _ _ => hw, by simp [zimin]⟩
    · rintro ⟨h, hn, he⟩
      have hh : h 0 = w := by simpa [zimin] using he
      rw [← hh]
      exact hn 0 (by decide)
  | succ n ih =>
    rw [morphic_recursive]
    change (∃ v c, Instance (n+1) v ∧ c ≠ [] ∧ w = v ++ c ++ v) ↔ _
    simp only [ih]

theorem recursive_form (n : ℕ) (w : Word) :
    Instance (n + 2) w ↔
      ∃ v c, Instance (n + 1) v ∧ c ≠ [] ∧ w = v ++ c ++ v := Iff.rfl

theorem occurrence_factor (h : OccursAt v w p) : Factor v w := by
  obtain ⟨_, t, ht⟩ := h
  refine ⟨w.take p, t, ?_⟩
  simpa [ht, List.append_assoc] using (List.take_append_drop p w).symm

/-- The nonempty separator is obtained from the distance of two actual occurrences. -/
theorem window (n : ℕ) (hv : Instance (n + 1) v)
    (hp : OccursAt v w p) (hq : OccursAt v w q)
    (gap : p + v.length < q) : Contains (n + 2) w := by
  obtain ⟨hpb, r, hr⟩ := hp
  obtain ⟨hqb, t, ht⟩ := hq
  let d := q - p - v.length
  have hq : q = p + (v.length + d) := by dsimp [d]; omega
  have hdrop : r.drop d = v ++ t := by
    have he := ht
    rw [hq, ← List.drop_drop, hr, List.drop_append] at he
    simpa using he
  have hw : w = w.take p ++ v ++ r := by
    simpa [hr, List.append_assoc] using (List.take_append_drop p w).symm
  have hlen : p + v.length + r.length = w.length := by
    have := congrArg List.length hw
    simp [List.length_take, Nat.min_eq_left hpb] at this
    omega
  have hd : 0 < d ∧ d ≤ r.length := by dsimp [d]; omega
  have hc : r.take d ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [List.length_take, Nat.min_eq_left hd.2] at this
    omega
  refine ⟨v ++ r.take d ++ v, ⟨v, r.take d, hv, hc, rfl⟩, w.take p, t, ?_⟩
  calc
    w = w.take p ++ v ++ r := hw
    _ = w.take p ++ v ++ (r.take d ++ r.drop d) := by rw [List.take_append_drop]
    _ = w.take p ++ (v ++ r.take d ++ v) ++ t := by rw [hdrop]; simp [List.append_assoc]

theorem free_window (hfree : Free (n + 2) w) (hv : Instance (n + 1) v)
    (hp : OccursAt v w p) (hq : OccursAt v w q) : q ≤ p + v.length := by
  by_contra h
  exact hfree (window n hv hp hq (by omega))

theorem morphic_window (hv : MorphicInstance (n+1) v)
    (hp : OccursAt v w p) (hq : OccursAt v w q) (gap : p + v.length < q) :
    ∃ u, MorphicInstance (n+2) u ∧ Factor u w := by
  obtain ⟨u, hu, hf⟩ := window n ((instance_iff_morphic n v).mpr hv) hp hq gap
  exact ⟨u, (instance_iff_morphic (n+1) u).mp hu, hf⟩

/-- Equal variable images are allowed, including the unary instance 000. -/
example : MorphicInstance 2 [false, false, false] := by
  refine ⟨fun _ => [false], ?_, rfl⟩
  simp
example : Instance 2 [false, false, false] := by
  exact ⟨[false], [false], by simp [Instance], by decide, rfl⟩
/-- Touching two copies has separator length zero. It says nothing about other pairs. -/
example : (1 : ℕ) - 0 - ([false] : Word).length = 0 := rfl
example : OccursAt [false] [false, false, false] 0 ∧
    OccursAt [false] [false, false, false] 1 ∧
    Contains 2 [false, false, false] := by
  refine ⟨⟨by decide, [false, false], rfl⟩, ⟨by decide, [false], rfl⟩, ?_⟩
  exact ⟨_, ⟨[false], [false], by simp [Instance], by decide, rfl⟩, [], [], rfl⟩

/-- `MorphicFree n w`: no factor of `w` is a morphic instance of `Zₙ`. The two definitions after it, `LowerGoal` and
`UpperGoal`, state the two bounds in these terms; they are proved in `Zimin.F42.Lower.lowerGoal` and
`Zimin.F42.BlockCatalogue.morphic_upper_goal`. -/
def MorphicFree (n : ℕ) (w : Word) : Prop := ¬ ∃ v, MorphicInstance n v ∧ Factor v w
def LowerGoal : Prop := ∃ w : Word, w.length = 18614 ∧ MorphicFree 4 w
def UpperGoal : Prop := ∀ w : Word, MorphicFree 4 w → w.length ≤ 18614

end Zimin.Words
