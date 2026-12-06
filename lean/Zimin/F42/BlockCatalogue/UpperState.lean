import Zimin.F42.BlockCatalogue.UpperFast

namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

def seenOf (P : List NStep) : List ℕ := nSet ((P.map NStep.w).reverse)

theorem seenOf_snoc (P : List NStep) (s : NStep) :
    seenOf (P ++ [s]) = insSet s.w (seenOf P) := by simp [seenOf, nSet]

theorem mem_seenOf {P : List NStep} {i : ℕ} :
    i ∈ seenOf P ↔ ∃ s ∈ P, s.w = i := by simp [seenOf, mem_nSet]

def hotStep (kt : ℕ → ℕ) (s : NStep) : History :=
  match s.role with
  | .final => []
  | .opn d => if kt s.w ≤ 2 then [] else [(s.w,d)]

def hotOf (kt : ℕ → ℕ) (P : List NStep) : History := P.reverse.flatMap (hotStep kt)

theorem hotOf_snoc (kt : ℕ → ℕ) (P : List NStep) (s : NStep) :
    hotOf kt (P ++ [s]) = hotStep kt s ++ hotOf kt P := by simp [hotOf]

private theorem hot_stats_aux (kt : ℕ → ℕ) (z : ℕ) (hz : 2 < kt z) (P : List NStep) :
    openStats z (P.flatMap (hotStep kt)) =
      ((((P.filter fun s => s.w = z).filter fun s => s.role.isOpen).length),
       ((P.filter fun s => s.w = z).map fun s => s.role.dist).sum) := by
  induction P with
  | nil => rfl
  | cons s P ih =>
    by_cases he : s.w = z
    · cases hr : s.role with
      | final => simp [List.flatMap_cons, hotStep, hr, ih, he, Role.isOpen, Role.dist]
      | opn d =>
        simp [List.flatMap_cons, hotStep, hr, he, Nat.not_le.mpr hz, openStats, ih, Role.isOpen, Role.dist]
        omega
    · by_cases hk : kt s.w ≤ 2 <;> cases hr : s.role <;>
        simp [List.flatMap_cons, hotStep, hr, hk, he, openStats, ih, Role.isOpen, Role.dist]

private theorem sum_rev_nat (xs : List ℕ) : xs.reverse.sum = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sum_append_nat, ih, Nat.add_comm]

private theorem hot_stats (kt : ℕ → ℕ) (z : ℕ) (hz : 2 < kt z) (P : List NStep) :
    openStats z (hotOf kt P) =
      ((((P.filter fun s => s.w = z).filter fun s => s.role.isOpen).length),
       ((P.filter fun s => s.w = z).map fun s => s.role.dist).sum) := by
  simpa [hotOf, List.map_reverse, sum_rev_nat] using hot_stats_aux kt z hz P.reverse

private theorem seen_flag {P : List NStep} {z : ℕ} :
    (seenOf P).contains z = !(P.filter fun s => s.w = z).isEmpty := by
  rw [Bool.eq_iff_iff]
  simp [mem_seenOf, List.isEmpty_iff, List.filter_eq_nil_iff]

/-- Every extension satisfying the W1–W5 check passes the streaming tests. -/
theorem streaming_of_nOK {kt len : ℕ → ℕ} {P : List NStep} {s : NStep} (h : nOK kt len P s = true) :
    (seenOf P).contains s.w = s.f ∧
    ∀ d, s.role = .opn d → openOK kt len (hotOf kt P) s.w d = true := by
  simp only [nOK, nOKw, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨seen_flag.trans h.1.1.1.1.symm, ?_⟩
  intro d hd
  by_cases hk : kt s.w ≤ 2
  · simp [openOK, hk]
  · have h4 := h.1.2
    have h5 := h.2
    simp only [hd, Role.isOpen, Bool.not_true, Bool.false_or, decide_eq_true_eq] at h4
    simp only [hd, Role.dist] at h5
    simpa only [openOK, hk, if_false, hot_stats kt s.w (Nat.lt_of_not_ge hk), decide_eq_true_eq] using And.intro h4 h5

end Zimin.F42.BlockCatalogue.FastCover
