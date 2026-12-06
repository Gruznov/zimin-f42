import Zimin.F42.BlockCatalogue.Cover

/-! A pending queue predicts the W1 flag on its first future arrival at each label.
Only an open role at that same label can raise a flag of a previously promised triple. -/

namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks

def firstFlag (u : Word) : Queue → Option Bool
  | [] => none
  | (t,b)::es => if t.2.1 = u then some b else firstFlag u es

private theorem flagLast_target {z : Word} {d : ℕ} {T : List Tri} (hl : IsLoop z d T) :
    ∀ e ∈ flagLast T, e.2 = true → e.1.2.1 = z := by
  intro e he h
  simp only [flagLast, List.mem_append, List.mem_map] at he
  rcases he with ⟨_, _, rfl⟩ | ⟨a, ha, rfl⟩
  · cases h
  · have hl' : T.getLast? = some a := by simpa using ha
    simpa [hl'] using loop_last hl

private theorem merge_firstFlag {z u : Word} (hne : u ≠ z) :
    ∀ (q v : Queue), Agree q v → (∀ e ∈ v, e.2 = true → e.1.2.1 = z) →
      ∀ b, firstFlag u q = some b → firstFlag u (merge q v) = some b := by
  intro q
  induction q with
  | nil => intro v ha hv b h; cases h
  | cons e q ih =>
    intro v ha hv b h
    cases v with
    | nil => simpa [merge_nil_right] using h
    | cons e' v =>
      obtain ⟨t,f⟩ := e
      obtain ⟨t',f'⟩ := e'
      obtain ⟨he,ht⟩ := agree_cons.mp ha
      change t = t' at he
      subst t'
      by_cases hh : t.2.1 = u
      · have hf : f' = false := by
          cases h' : f' with
          | false => rfl
          | true => exact False.elim (hne (hh.symm.trans (hv _ (List.mem_cons_self ..) h')))
        simpa [firstFlag, merge, hh, hf] using h
      · simp only [firstFlag, hh, if_false] at h
        simpa [merge, firstFlag, hh] using ih v ht (fun x hx => hv x (List.mem_cons_of_mem _ hx)) b h

theorem role_firstFlag {κ : Word → ℕ} {z u : Word} {ρ σ : Queue} {f b : Bool} {r : Role}
    (h : RoleOK κ z ρ f r σ) (hne : u ≠ z) (hf : firstFlag u ρ = some b) : firstFlag u σ = some b := by
  cases r with
  | final => simpa only [h.2] using hf
  | opn d =>
    obtain ⟨_, T, hl, _, ha, _, _, rfl⟩ := h
    exact merge_firstFlag hne ρ (flagLast T) ha (flagLast_target hl) b hf

theorem prefix_flag {κ : Word → ℕ} {x : Word} {P R : List Step} {s : Step}
    (h : IsBlockWalk κ x (P ++ s :: R)) : s.f = true ↔ ∃ e ∈ P, e.w = s.w := by
  have hc : WConds κ ((P ++ [s]) ++ R) := by simpa using h.2.2.2.2
  have hw := (wconds_append hc).1 P.length (by simp)
  rwa [List.getElem_concat_length rfl, exists_prev_iff] at hw

theorem prefix_forced {κ : Word → ℕ} {x : Word} {P R : List Step} {s s' : Step}
    (h : IsBlockWalk κ x (P ++ s :: s' :: R)) :
    ∃ lam, Forced s.w s.sigma s'.w s'.rho s'.f lam := by
  obtain ⟨lam, hf⟩ := h.2.2.1 P.length (by simp)
  exact ⟨lam, by simpa [List.getElem_append_right] using hf⟩

/-- Necessary for any completion. For the first pending triple to a label, the current
flag already records whether the label has appeared through the departure step. -/
theorem pending_firstFlag {κ : Word → ℕ} {x : Word} {P : List Step} {s : Step} {R : List Step}
    (h : IsBlockWalk κ x (P ++ s :: R)) (u : Word) (b : Bool) (hf : firstFlag u s.sigma = some b) :
    b = true ↔ ∃ e ∈ P ++ [s], e.w = u := by
  induction R generalizing P s with
  | nil =>
    have hs : s.sigma = [] := by simpa using h.2.2.2.1
    simp [hs, firstFlag] at hf
  | cons a as ih =>
    have h' : IsBlockWalk κ x ((P ++ [s]) ++ a :: as) := by simpa using h
    obtain ⟨lam, hs⟩ := prefix_forced h
    change s.sigma = ((s.w, a.w, lam), a.f) :: a.rho at hs
    by_cases he : a.w = u
    · subst u
      have hb : a.f = b := by simpa [hs, firstFlag] using hf
      rw [← hb]
      exact prefix_flag h'
    · have ha : firstFlag u a.rho = some b := by simpa [hs, firstFlag, he] using hf
      have hr := (h.2.1 a (by simp)).2.2.2
      have hh := ih h' (role_firstFlag hr (Ne.symm he) ha)
      refine hh.trans ⟨?_, ?_⟩
      · rintro ⟨e, hm, eq⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact ⟨e, hm, eq⟩
        · exact False.elim (he ((List.mem_singleton.mp hm).symm ▸ eq))
      · rintro ⟨e, hm, eq⟩
        exact ⟨e, List.mem_append_left _ hm, eq⟩

end Zimin.F42.BlockCatalogue.FastCover
