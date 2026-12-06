import Zimin.F42.BlockCatalogue.UpperLook
import Zimin.F42.BlockCatalogue.UpperState
import Zimin.F42.BlockCatalogue.UpperPromise

namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

def firstFlagN (u : ℕ) : NQueue → Option Bool
  | [] => none
  | (t,b)::es => if t.2.1 = u then some b else firstFlagN u es

private theorem firstFlagN_mem {u : ℕ} {q : NQueue} {b : Bool} (h : firstFlagN u q = some b) :
    ∃ e ∈ q, e.1.2.1 = u := by
  induction q with
  | nil => cases h
  | cons e q ih =>
    by_cases he : e.1.2.1 = u
    · exact ⟨e, List.mem_cons_self .., he⟩
    · obtain ⟨t, ht, hr⟩ := ih (by simpa [firstFlagN, he] using h)
      exact ⟨t, List.mem_cons_of_mem _ ht, hr⟩

private theorem firstFlagN_enc (N : Numbering) {u : Word} (hu : FactorMinimal3 u) {q : Queue}
    (hq : ∀ e ∈ q, FactorMinimal3 e.1.2.1) :
    firstFlagN (N.rk u) (encQ N q) = firstFlag u q := by
  induction q with
  | nil => rfl
  | cons e q ih =>
    have eq := N.rk_inj (hq e (List.mem_cons_self ..)) hu
    simpa [encQ, encT, firstFlag, firstFlagN, eq] using
      (show (if e.1.2.1 = u then some e.2 else firstFlagN (N.rk u) (encQ N q)) =
        (if e.1.2.1 = u then some e.2 else firstFlag u q) from
          congrArg (fun a => if e.1.2.1 = u then some e.2 else a) (ih fun t ht => hq t (List.mem_cons_of_mem _ ht)))

theorem seenOf_enc (N : Numbering) {P : List Step} (hP : ∀ s ∈ P, FactorMinimal3 s.w)
    {u : Word} (hu : FactorMinimal3 u) :
    (seenOf (P.map (encS N))).contains (N.rk u) = true ↔ ∃ s ∈ P, s.w = u := by
  simp only [List.contains_iff_mem, mem_seenOf, List.mem_map]
  constructor
  · rintro ⟨_, ⟨s, hs, rfl⟩, he⟩
    exact ⟨s, hs, (N.rk_inj (hP s hs) hu).1 he⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨encS N s, ⟨s, hs, rfl⟩, rfl⟩

private theorem future_of_first {seen read : List ℕ} {q : NQueue}
    (h : ∀ u, u ∉ read → ∀ b, firstFlagN u q = some b → seen.contains u = b) :
    future seen q read = true := by
  induction q generalizing read with
  | nil => rfl
  | cons e q ih =>
    obtain ⟨⟨a,z,d⟩,flag⟩ := e
    by_cases hz : z ∈ read
    · simp only [future, List.contains_iff_mem.mpr hz, if_true]
      apply ih
      intro u hu b hb
      have he : z ≠ u := by rintro rfl; exact hu hz
      apply h u hu b
      simpa [firstFlagN, he] using hb
    · have hn : read.contains z = false := by simpa using hz
      have hf := h z hz flag (by simp [firstFlagN])
      simp only [future, hn, Bool.false_eq_true, if_false, hf, beq_self_eq_true, Bool.true_and]
      apply ih
      intro u hu b hb
      have hr : u ∉ read := fun hm => hu (List.mem_cons_of_mem _ hm)
      have he : z ≠ u := by rintro rfl; exact hu (List.mem_cons_self ..)
      apply h u hr b
      simpa [firstFlagN, he] using hb

/-- A genuine block walk passes the numerical pending-queue test at each departure. -/
theorem future_of_walk (N : Numbering) {κ : Word → ℕ} {x : Word} {P R : List Step} {s : Step}
    (h : IsBlockWalk κ x (P ++ s :: R)) :
    future (seenOf ((P ++ [s]).map (encS N))) (encQ N s.sigma) [] = true := by
  apply future_of_first
  intro i _ b hb
  obtain ⟨e, he, hnum⟩ := firstFlagN_mem hb
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  change N.rk v.1.2.1 = i at hnum
  subst i
  have hs := h.2.1 s (by simp)
  have hq := queue_tgt hs.2.2.1
  have hu := hq v hv
  rw [firstFlagN_enc N hu hq] at hb
  have hP (a : Step) (ha : a ∈ P ++ [s]) : FactorMinimal3 a.w := by
    have hh : a ∈ (P ++ [s]) ++ R := List.mem_append_left _ ha
    exact (h.2.1 a (by simpa using hh)).1
  exact Bool.eq_iff_iff.mpr ((seenOf_enc N hP hu).trans (pending_firstFlag h v.1.2.1 b hb).symm)

end Zimin.F42.BlockCatalogue.FastCover
