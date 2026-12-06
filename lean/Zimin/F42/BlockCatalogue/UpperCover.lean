import Zimin.F42.BlockCatalogue.UpperRead

/-! The streaming checker certifies coverage for actual block walks. It may explore
extra branches. A missing rank or exhausted positive branch makes the check fail. -/
namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

private def visits (N : Numbering) (P : List Step) : List ℕ := seenOf (P.map (encS N))
private def previous (N : Numbering) (kt : ℕ → ℕ) (P : List Step) : History := hotOf kt (P.map (encS N))
private def spent (P : List Step) : ℕ := (P.map Step.weight).sum
private def Covered (N : Numbering) (t : ℕ) (rows : List Row) (W : List Step) : Prop :=
  ∃ r ∈ rows, RowKey N r (key (N.lab t) W) ∧ (advance W : ℤ) ≤ r.weight

private theorem visits_snoc (N : Numbering) (P : List Step) (s : Step) :
    visits N (P ++ [s]) = insSet (N.rk s.w) (visits N P) := by
  simp only [visits, List.map_append, List.map_singleton, seenOf_snoc, encS]

private theorem previous_snoc (N : Numbering) (kt : ℕ → ℕ) (P : List Step) (s : Step) :
    previous N kt (P ++ [s]) = (match s.role with
      | .final => previous N kt P
      | .opn d => if kt (N.rk s.w) ≤ 2 then previous N kt P else (N.rk s.w,d) :: previous N kt P) := by
  simp only [previous, List.map_append, List.map_singleton, hotOf_snoc, hotStep, encS]
  cases hr : s.role <;> by_cases hb : kt (N.rk s.w) ≤ 2 <;> simp [hr,hb]

private theorem spent_snoc {P : List Step} {s : Step} {y : Word} {q : Queue} {f : Bool} {lam : ℕ}
    (hs : Forced s.w s.sigma y q f lam) : spent (P ++ [s]) = spent P + lam := by
  unfold Forced at hs
  simp [spent, List.map_append, sum_append_nat, Step.weight, hs]

private theorem leaf_covered (N : Numbering) {t : ℕ} {rows : List Row} {P : List Step} {s : Step}
    (hm : ∀ v ∈ P ++ [s], FactorMinimal3 v.w)
    (hc : rowsCover t (N.rk s.w) (visits N (P ++ [s])) (spent P) rows = true) :
    Covered N t rows (P ++ [s]) := by
  obtain ⟨r, hr, he⟩ := List.any_eq_true.mp hc
  obtain ⟨hsrc, hdst, hlabels, hw⟩ := of_decide_eq_true he
  refine ⟨r, hr, ⟨?_, ?_, ?_⟩, ?_⟩
  · show N.lab t = N.lab r.src
    rw [hsrc]
  · show (P ++ [s]).getLast?.map Step.w = some (N.lab (r.dst - 3502))
    simp [hdst, N.lab_rk s.w (hm s (by simp))]
  · intro u
    show (∃ e ∈ P ++ [s], e.w = u) ↔ ∃ i ∈ r.labels, N.lab i = u
    rw [hlabels]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨N.rk v.w, ?_, N.lab_rk v.w (hm v hv)⟩
      exact List.contains_iff_mem.mp ((seenOf_enc N hm (hm v hv)).2 ⟨v, hv, rfl⟩)
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨w, hw, hv'⟩ := mem_seenOf.mp hi
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      change N.rk v.w = i at hv'
      exact ⟨v, hv, by rw [← hv', N.lab_rk v.w (hm v hv)]⟩
  · simpa [advance, spent] using hw

private theorem cover_suffix (N : Numbering) (A : List ℕ) (rt : ℕ → List (ℕ × List NTri))
    (κ : Word → ℕ) (kt len : ℕ → ℕ) (hR : RetCompleteOn N A rt)
    (hk : ∀ i ∈ A, κ (N.lab i) = kt i) (hl : ∀ i ∈ A, (N.lab i).length = len i)
    (rows : List Row) (t : ℕ) {R : List Step} {P : List Step} {s : Step} {fuel : ℕ}
    (h : IsBlockWalk κ (N.lab t) (P ++ s :: R))
    (v : visitAhead (A.contains ·) rt kt len (fun z zs w => rowsCover t z zs w rows)
      fuel (N.rk s.w) (encQ N s.rho) s.f (visits N P) (previous N kt P) (spent P) = true) :
    Covered N t rows (P ++ s :: R) := by
  induction fuel generalizing P s R with
  | zero => cases v
  | succ n ih =>
    have hs := h.2.1 s (by simp)
    have hm (e : Step) (he : e ∈ P) : FactorMinimal3 e.w := (h.2.1 e (List.mem_append_left _ he)).1
    have hflag : (visits N P).contains (N.rk s.w) = s.f :=
      Bool.eq_iff_iff.mpr ((seenOf_enc N hm hs.1).trans (prefix_flag h).symm)
    rw [visitAhead, hflag] at v
    simp at v
    have ha : N.rk s.w ∈ A := v.1
    have hn := N.lab_rk s.w hs.1
    have hc : WConds κ ((P ++ [s]) ++ R) := by simpa using h.2.2.2.2
    have he := nOK_of_wconds N (kt := kt) (len := len) hm hs.1 (by rw [← hk _ ha, hn])
      (by rw [← hl _ ha, hn]) (wconds_append hc)
    have htest := (streaming_of_nOK he).2
    have hkeep : (match s.role with
      | .final => true
      | .opn d => openOK kt len (previous N kt P) (N.rk s.w) d) = true := by
      cases hr : s.role with
      | final => rfl
      | opn d => exact htest d hr
    have ht := v.2 (encS N s) (encS_mem_nCands N hR hk hs ha)
    simp only [encS] at ht
    replace ht := ht.resolve_left (by intro hn; cases hkeep.symm.trans hn)
    cases R with
    | nil =>
      have hσ : s.sigma = [] := by simpa using h.2.2.2.1
      have leaf : rowsCover t (N.rk s.w) (visits N (P ++ [s])) (spent P) rows = true := by
        simpa [hσ, encQ, visits_snoc] using ht
      exact leaf_covered N (fun a ha => (h.2.1 a ha).1) leaf
    | cons a as =>
      have h' : IsBlockWalk κ (N.lab t) ((P ++ [s]) ++ a :: as) := by simpa using h
      obtain ⟨lam, hσ⟩ := prefix_forced h
      have hw := spent_snoc (P := P) hσ
      have hq : encQ N s.sigma = ((N.rk s.w, N.rk a.w, lam), a.f) :: encQ N a.rho := by
        change s.sigma = ((s.w, a.w, lam), a.f) :: a.rho at hσ
        rw [hσ]
        rfl
      have hf := future_of_walk N h
      change future (visits N (P ++ [s])) (encQ N s.sigma) [] = true at hf
      rw [visits_snoc] at hf
      rw [hq] at ht hf
      simp only [hf, Bool.not_true, Bool.false_or] at ht
      have next := ih h' (by
        simpa [visits_snoc, previous_snoc, hw] using ht)
      simpa using next

/-- Verified coverage of each true block walk, allowing the numerical checker to keep additional candidates. -/
theorem checkAhead_covers (N : Numbering) (A : List ℕ) (rt : ℕ → List (ℕ × List NTri))
    (κ : Word → ℕ) (kt len : ℕ → ℕ) (hR : RetCompleteOn N A rt)
    (hk : ∀ i ∈ A, κ (N.lab i) = kt i) (hl : ∀ i ∈ A, (N.lab i).length = len i)
    (rows : List Row) (t fuel : ℕ) (ht : t < 3502) (hc : checkAhead A rt kt len t rows fuel = true)
    {W : List Step} (h : IsBlockWalk κ (N.lab t) W) :
    ∃ r ∈ rows, RowKey N r (key (N.lab t) W) ∧ (advance W : ℤ) ≤ r.weight := by
  cases W with
  | nil => cases h.1
  | cons s R =>
    obtain ⟨hs, hρ, hf⟩ : s.w = N.lab t ∧ s.rho = [] ∧ s.f = false := by simpa using h.1
    apply cover_suffix N A rt κ kt len hR hk hl rows t (P := []) (s := s) (R := R) (fuel := fuel) h
    simpa [checkAhead, hs, hρ, hf, N.rk_lab t ht, visits, seenOf, nSet, previous, hotOf, spent, encQ] using hc

end Zimin.F42.BlockCatalogue.FastCover
