import Zimin.F42.BlockCatalogue.Defs

/-!
# BlockCatalogue: completeness of the numeric search

`nTracesOn_complete`: if the table `rt` holds every first return of the labels of ranks `A` (`RetCompleteOn`), the
capacities and lengths agree with `kt` and `len` on `A`, and the search from `t` stays in `A`, then the trace of every
block walk with entry label `lab t` is among the traces found. The proof is an induction on the kept nodes of the search
(`Kept`): the encoding of each kept node is a node of the search tree. A root is a candidate of `Arr(t; (); 0)`; a child
is the forced transition from the last departure queue followed by an allowed role (`encS_mem_nCands`) that keeps
(W1)–(W5) (`nOK_of_wconds`). The depth reserve suffices by `kept_length_le` with the labels of `A`.
-/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

/-! ## The numbering is injective on labels -/

theorem Numbering.rk_inj (N : Numbering) {u v : Word} (hu : FactorMinimal3 u) (hv : FactorMinimal3 v) :
    N.rk u = N.rk v ↔ u = v :=
  ⟨fun h => by rw [← N.lab_rk u hu, ← N.lab_rk v hv, h], fun h => h ▸ rfl⟩

theorem Numbering.lab_inj (N : Numbering) {i j : ℕ} (hi : i < 3502) (hj : j < 3502) : N.lab i = N.lab j ↔ i = j :=
  ⟨fun h => by rw [← N.rk_lab i hi, ← N.rk_lab j hj, h], fun h => h ▸ rfl⟩

/-- The target of a transition triple is a label. -/
theorem isTriple_tgt {y z : Word} {lam : ℕ} (h : IsTriple y z lam) : FactorMinimal3 z := by
  obtain ⟨-, B, hB, hz, -⟩ := h
  exact boundary_shortest_minimal hB hz

theorem queue_tgt {z : Word} {q : Queue} (h : QueueAt z q) : ∀ e ∈ q, FactorMinimal3 e.1.2.1 :=
  fun e he => isTriple_tgt (h.1.1 e he)

/-! ## Encodings of queues -/

theorem nMerge_nil_right (q : NQueue) : nMerge q [] = q := by cases q <;> rfl

theorem encQ_merge (N : Numbering) : ∀ q q' : Queue, encQ N (merge q q') = nMerge (encQ N q) (encQ N q')
  | (t, f) :: q, (t', f') :: q' => by
    show (encT N t, f || f') :: encQ N (merge q q') = (encT N t, f || f') :: nMerge (encQ N q) (encQ N q')
    rw [encQ_merge N q q']
  | [], q' => by cases q' <;> rfl
  | e :: q, [] => by rw [merge_nil_right]; exact (nMerge_nil_right _).symm

theorem encQ_flagLast (N : Numbering) (T : List Tri) : encQ N (flagLast T) = nFlagLast (T.map (encT N)) := by
  rcases List.eq_nil_or_concat T with rfl | ⟨T', a, rfl⟩
  · rfl
  · simp [encQ, flagLast, nFlagLast, List.concat_eq_append, Function.comp_def]

theorem agreeB_of_agree (N : Numbering) : ∀ q q' : Queue, Agree q q' → agreeB (encQ N q) (encQ N q') = true
  | a :: q, b :: q', h => by
    obtain ⟨h1, h2⟩ := agree_cons.mp h
    show (decide (encT N a.1 = encT N b.1) && agreeB (encQ N q) (encQ N q')) = true
    rw [h1, agreeB_of_agree N q q' h2]
    simp
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem r3B_true (z : ℕ) : ∀ (q : NQueue) (n : ℕ),
    (∀ i (hi : i < q.length), q[i].1.2.1 = z → (∀ j (hj : j < i), q[j].1.2.1 ≠ z) → i + 1 = n) → r3B z q n = true
  | [], _, _ => rfl
  | e :: q, n, h => by
    unfold r3B
    split
    · next he =>
      have := h 0 (by simp) he (fun j hj => absurd hj (Nat.not_lt_zero _))
      simp only [decide_eq_true_eq]; omega
    · next he =>
      apply r3B_true z q (n - 1)
      intro i hi hz hfirst
      have := h (i + 1) (by simp; omega) hz (fun j hj => by
        cases j with
        | zero => exact he
        | succ j => exact hfirst j (by omega))
      omega

theorem getElem_encQ (N : Numbering) (q : Queue) (k : ℕ) (hk : k < (encQ N q).length) :
    (encQ N q)[k] = (encT N (q[k]'(by simpa [encQ] using hk)).1, (q[k]'(by simpa [encQ] using hk)).2) := by
  simp [encQ]

theorem r3_enc (N : Numbering) {z : Word} {ρ : Queue} (hz : FactorMinimal3 z) (hρ : ∀ e ∈ ρ, FactorMinimal3 e.1.2.1)
    {n : ℕ} (h : ∀ i (hi : i < ρ.length), ρ[i].1.2.1 = z → (∀ j (hj : j < i), ρ[j].1.2.1 ≠ z) → i + 1 = n) :
    r3B (N.rk z) (encQ N ρ) n = true := by
  apply r3B_true
  intro i hi hzi hfirst
  have hi' : i < ρ.length := by simpa [encQ] using hi
  rw [getElem_encQ] at hzi
  refine h i hi' ((N.rk_inj (hρ _ (List.getElem_mem _)) hz).mp hzi) (fun j hj hjz => hfirst j hj ?_)
  rw [getElem_encQ]
  exact congrArg N.rk hjz

/-! ## Candidates and (W1)–(W5) -/

/-- An allowed step at a label of `A` is a candidate of the search. -/
theorem encS_mem_nCands (N : Numbering) {A : List ℕ} {rt : ℕ → List (ℕ × List NTri)} {kt : ℕ → ℕ}
    {κ : Word → ℕ} (hR : RetCompleteOn N A rt) (hκ : ∀ i ∈ A, κ (N.lab i) = kt i) {s : Step} (hs : StepOK κ s)
    (hA : N.rk s.w ∈ A) : encS N s ∈ nCands rt kt (N.rk s.w) (encQ N s.rho) s.f := by
  obtain ⟨hz, hρ, -, hrole⟩ := hs
  have ht := queue_tgt hρ
  have hne : ∀ e ∈ s.rho, N.rk e.1.2.1 = N.rk s.w → e.1.2.1 = s.w := fun e he h => (N.rk_inj (ht e he) hz).mp h
  cases hr : s.role with
  | final =>
    rw [hr] at hrole
    obtain ⟨h1, hσ⟩ := hrole
    apply List.mem_append_left
    have c : noTo (N.rk s.w) (encQ N s.rho) = true := by
      simp only [noTo, encQ, encT, List.all_map, List.all_eq_true, Function.comp_def, decide_eq_true_eq]
      exact fun e he h => h1 e he (hne e he h)
    simp [c, encS, hr, hσ]
  | opn d =>
    rw [hr] at hrole
    obtain ⟨hret, T, hT, h1, h2, h3, h4, hσ⟩ := hrole
    apply List.mem_append_right
    rw [List.mem_filterMap]
    refine ⟨(d, T.map (encT N)), ?_, ?_⟩
    · have := hR _ hA d T
      rw [N.lab_rk s.w hz] at this
      exact this hret hT
    · have c1 : noFlagTo (N.rk s.w) (encQ N s.rho) = true := by
        simp only [noFlagTo, encQ, encT, List.all_map, List.all_eq_true, Function.comp_def, Bool.or_eq_true,
          Bool.not_eq_true', decide_eq_true_eq]
        intro e he
        cases h : e.2
        · exact Or.inl rfl
        · exact Or.inr fun h' => h1 e he h (hne e he h')
      have c2 : agreeB (encQ N s.rho) (nFlagLast (T.map (encT N))) = true := by
        rw [← encQ_flagLast]; exact agreeB_of_agree N _ _ h2
      have c3 : r3B (N.rk s.w) (encQ N s.rho) (T.map (encT N)).length = true := by
        rw [List.length_map]; exact r3_enc N hz ht h3
      have c4 : kt (N.rk s.w) = κ s.w := by rw [← hκ _ hA, N.lab_rk s.w hz]
      have c5 : (!(s.f && decide (κ s.w = 2))) = true := by cases hf : s.f <;> simp_all
      simp only [c1, c2, c3, c4, c5, Bool.and_self, if_true]
      simp [encS, encQ_merge, encQ_flagLast, hr, hσ]

theorem arrivals_enc (N : Numbering) {P : List Step} {u : Word} (hP : ∀ t ∈ P, FactorMinimal3 t.w)
    (hu : FactorMinimal3 u) : (P.map (encS N)).filter (fun t => decide (t.w = N.rk u)) = (arrivals P u).map (encS N) := by
  rw [List.filter_map, arrivals]
  congr 1
  apply List.filter_congr
  intro t ht
  exact decide_eq_decide.mpr (N.rk_inj (hP t ht) hu)

theorem exists_prev_iff {P : List Step} {s : Step} :
    (∃ j < P.length, (P ++ [s])[j]?.map Step.w = some s.w) ↔ ∃ t ∈ P, t.w = s.w := by
  constructor
  · rintro ⟨j, hj, h⟩
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.map_some'] at h
    exact ⟨P[j], List.getElem_mem hj, Option.some.inj h⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht
    exact ⟨j, hj, by rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj, Option.map_some', h]⟩

theorem role_isOpen_false {r : Role} : r.isOpen = false ↔ r = .final := by cases r <;> simp [Role.isOpen]

/-- (W1)–(W5) for a step and its predecessors give the boolean check of the search. -/
theorem nOK_of_wconds (N : Numbering) {κ : Word → ℕ} {kt len : ℕ → ℕ} {P : List Step} {s : Step}
    (hP : ∀ t ∈ P, FactorMinimal3 t.w) (hs : FactorMinimal3 s.w) (hk : kt (N.rk s.w) = κ s.w)
    (hl : len (N.rk s.w) = s.w.length) (h : WConds κ (P ++ [s])) : nOK kt len (P.map (encS N)) (encS N s) = true := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have harr : arrivals (P ++ [s]) s.w = arrivals P s.w ++ [s] := by simp [arrivals, List.filter_append]
  have hw1 := h1 P.length (by simp)
  rw [List.getElem_concat_length rfl, exists_prev_iff] at hw1
  have e1 : (arrivals P s.w ≠ []) ↔ ∃ t ∈ P, t.w = s.w := by
    rw [Ne, arrivals, List.filter_eq_nil_iff]; simp
  have hw2 := h2 s.w
  have hw3 := h3 s.w
  have hw4 := h4 s.w
  have hw5 := h5 s.w
  rw [harr] at hw2 hw3 hw4 hw5
  unfold nOK
  rw [show (encS N s).w = N.rk s.w from rfl, arrivals_enc N hP hs]
  generalize arrivals P s.w = L at e1 hw2 hw3 hw4 hw5
  have ew : (encS N s).w = N.rk s.w := rfl
  have ef0 : (encS N s).f = s.f := rfl
  have er : (encS N s).role = s.role := rfl
  simp only [nOKw, ew, ef0, er, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  have ef : (L.map (encS N)).filter (fun t => t.role.isOpen) = (L.filter fun t => t.role.isOpen).map (encS N) := by
    rw [List.filter_map]; rfl
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · show s.f = !(L.map (encS N)).isEmpty
    rw [Bool.eq_iff_iff, hw1, ← e1]
    cases L <;> simp
  · simp only [List.length_map, List.length_append, List.length_singleton] at hw2 ⊢
    rw [hk]; exact hw2
  · show s.role.isOpen = true ∨ (L.map (encS N)).all (fun t => t.role.isOpen) = true
    cases hr : s.role.isOpen
    · right
      rw [role_isOpen_false] at hr
      rw [List.filter_append, List.length_append] at hw3
      have h0 : (L.filter fun t => decide (t.role = .final)).length = 0 := by
        have : ([s].filter fun t => decide (t.role = .final)).length = 1 := by simp [hr]
        omega
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
      simp only [List.all_map, List.all_eq_true, Function.comp_def]
      intro t ht
      have := h0 t ht
      cases h' : t.role.isOpen
      · rw [role_isOpen_false] at h'; simp [h'] at this
      · exact h'
    · left; rfl
  · show s.role.isOpen = false ∨ ((L.map (encS N)).filter fun t => t.role.isOpen).length + 1 ≤ kt (N.rk s.w) - 1
    cases hr : s.role.isOpen
    · left; rfl
    · right
      rw [ef, List.length_map, hk]
      rw [List.filter_append, List.length_append] at hw4
      have : ([s].filter fun t => t.role.isOpen).length = 1 := by simp [hr]
      omega
  · show ((L.map (encS N)).map fun t => t.role.dist).sum + s.role.dist ≤ len (N.rk s.w)
    rw [hl, List.map_map]
    rw [List.map_append, sum_append_nat] at hw5
    simpa [Function.comp_def, encS] using hw5

/-! ## The search tree -/

section tree
variable {rt : ℕ → List (ℕ × List NTri)} {kt len : ℕ → ℕ}

theorem self_mem_nTree {n : ℕ} (hn : 0 < n) (P : List NStep) : P ∈ nTree rt kt len n P := by
  cases n with
  | zero => omega
  | succ n => exact List.mem_cons_self ..

/-- A child of a node of the tree is in the tree, if the depth reserve allows it. -/
theorem mem_nTree_snoc : ∀ (n : ℕ) (P Q : List NStep) (c : NStep), Q ∈ nTree rt kt len n P →
    c ∈ nChildren rt kt len Q → Q.length + 1 < P.length + n → Q ++ [c] ∈ nTree rt kt len n P
  | 0, _, _, _, h, _, _ => by simp [nTree] at h
  | n + 1, P, Q, c, h, hc, hl => by
    simp only [nTree, List.mem_cons, List.mem_flatMap] at h ⊢
    rcases h with rfl | ⟨c', hc', hQ⟩
    · right; exact ⟨c, hc, self_mem_nTree (by omega) _⟩
    · right; exact ⟨c', hc', mem_nTree_snoc n _ Q c hQ hc (by simp; omega)⟩

end tree

theorem nScan_some {A : List ℕ} : ∀ {Ps : List (List NStep)} {trs : List Trace}, nScan A Ps = some trs →
    (∀ P ∈ Ps, nClosed A P = true) ∧ trs = (Ps.filter isDone).map nRec
  | [], trs, h => by simp only [nScan, Option.some.injEq] at h; subst h; simp
  | P :: Ps, trs, h => by
    unfold nScan at h
    split at h
    · next hc =>
      cases h' : nScan A Ps with
      | none => rw [h'] at h; simp at h
      | some r =>
        rw [h'] at h
        simp only [Option.map_some', Option.some.injEq] at h
        obtain ⟨h1, h2⟩ := nScan_some h'
        refine ⟨fun Q hQ => ?_, ?_⟩
        · rcases List.mem_cons.mp hQ with rfl | hQ
          · exact hc
          · exact h1 Q hQ
        · subst h; subst h2
          cases hd : isDone P <;> simp [hd, List.filter_cons]
    · simp at h

/-! ## Completeness -/

section complete
variable (N : Numbering) {A : List ℕ} {rt : ℕ → List (ℕ × List NTri)} {kt len : ℕ → ℕ} {κ : Word → ℕ}

theorem sum_kappa (hκ : ∀ i ∈ A, κ (N.lab i) = kt i) :
    ((A.map N.lab).map κ).sum = (A.map kt).sum := by
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun i hi => hκ i hi

theorem nodup_labs (hA : ∀ i ∈ A, i < 3502) (hnd : A.Nodup) : (A.map N.lab).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map]
  exact hnd.imp_of_mem fun ha hb hab h => hab ((N.lab_inj (hA _ ha) (hA _ hb)).mp h)

/-- The encoding of every kept node is a node of the search, and its labels have ranks in `A`. -/
theorem kept_mem_nodes (hA : ∀ i ∈ A, i < 3502) (hR : RetCompleteOn N A rt) (hκ : ∀ i ∈ A, κ (N.lab i) = kt i)
    (hlen : ∀ i ∈ A, (N.lab i).length = len i) (hnd : A.Nodup) {t : ℕ} (ht : t ∈ A)
    (hcl : ∀ Q ∈ nNodes rt kt len ((A.map kt).sum + 1) t, nClosed A Q = true)
    {P : List Step} (h : Kept κ (N.lab t) P) :
    P.map (encS N) ∈ nNodes rt kt len ((A.map kt).sum + 1) t ∧ ∀ s ∈ P, N.rk s.w ∈ A := by
  have hk : ∀ u, FactorMinimal3 u → N.rk u ∈ A → kt (N.rk u) = κ u := fun u hu h => by
    rw [← hκ _ h, N.lab_rk u hu]
  have hl : ∀ u, FactorMinimal3 u → N.rk u ∈ A → len (N.rk u) = u.length := fun u hu h => by
    rw [← hlen _ h, N.lab_rk u hu]
  induction h with
  | @start s h1 h2 h3 hs hw =>
    have hrk : N.rk s.w = t := by rw [h1, N.rk_lab t (hA t ht)]
    have hsA : N.rk s.w ∈ A := hrk ▸ ht
    refine ⟨?_, fun s' hs' => by rw [List.mem_singleton.mp hs']; exact hsA⟩
    have hc := encS_mem_nCands N hR hκ hs hsA
    rw [hrk, h2, h3] at hc
    have hok := nOK_of_wconds N (P := []) (s := s) (by simp) hs.1 (hk _ hs.1 hsA) (hl _ hs.1 hsA) hw
    simp only [List.map_nil] at hok
    simp only [List.map_cons, List.map_nil, nNodes, List.mem_flatMap]
    exact ⟨encS N s, List.mem_filter.mpr ⟨by simpa [encQ] using hc, hok⟩, self_mem_nTree (by omega) _⟩
  | @next P s s' lam hP hlast hf hs' hw ih =>
    obtain ⟨ihn, ihA⟩ := ih
    have hsteps := (kept_iff.mp hP).2.1
    have hmin : ∀ u ∈ P, FactorMinimal3 u.w := fun u hu => (hsteps u hu).1
    have hlast' : (P.map (encS N)).getLast? = some (encS N s) := by rw [List.getLast?_map, hlast]; rfl
    have hsig : (encS N s).sigma = ((N.rk s.w, N.rk s'.w, lam), s'.f) :: encQ N s'.rho := by
      show encQ N s.sigma = _
      rw [hf]; rfl
    have hs'A : N.rk s'.w ∈ A := by
      have := hcl _ ihn
      simp only [nClosed, hlast', hsig, decide_eq_true_eq] at this
      exact this
    refine ⟨?_, fun u hu => ?_⟩
    · have hch : encS N s' ∈ nChildren rt kt len (P.map (encS N)) := by
        simp only [nChildren, hlast', hsig]
        exact List.mem_filter.mpr ⟨encS_mem_nCands N hR hκ hs' hs'A,
          nOK_of_wconds N hmin hs'.1 (hk _ hs'.1 hs'A) (hl _ hs'.1 hs'A) hw⟩
      have hkept : Kept κ (N.lab t) (P ++ [s']) := .next hP hlast hf hs' hw
      have hlen' : (P ++ [s']).length ≤ (A.map kt).sum := by
        rw [← sum_kappa N hκ]
        refine kept_length_le hkept _ (nodup_labs N hA hnd) fun u hu => ?_
        have hmu : FactorMinimal3 u.w := by
          rcases List.mem_append.mp hu with hu | hu
          · exact hmin u hu
          · rw [List.mem_singleton.mp hu]; exact hs'.1
        have huA : N.rk u.w ∈ A := by
          rcases List.mem_append.mp hu with hu | hu
          · exact ihA u hu
          · rw [List.mem_singleton.mp hu]; exact hs'A
        exact List.mem_map.mpr ⟨_, huA, N.lab_rk _ hmu⟩
      simp only [nNodes, List.mem_flatMap] at ihn ⊢
      obtain ⟨r, hr, hn⟩ := ihn
      refine ⟨r, hr, ?_⟩
      rw [List.map_append, List.map_singleton]
      exact mem_nTree_snoc _ _ _ _ hn hch (by simp at hlen' ⊢; omega)
    · rcases List.mem_append.mp hu with hu | hu
      · exact ihA u hu
      · rw [List.mem_singleton.mp hu]; exact hs'A

/-- Completeness of the search: with the table of first returns complete on `A`, the capacities and the
lengths of the labels of `A` given by `kt` and `len`, and the search from `t` staying in `A`, the trace of every block
walk with entry label `lab t` is found. -/
theorem nTracesOn_complete {t : ℕ} {trs : List Trace} (hA : ∀ i ∈ A, i < 3502) (hR : RetCompleteOn N A rt)
    (κ : Word → ℕ) (hκ : ∀ i ∈ A, κ (N.lab i) = kt i) (hlen : ∀ i ∈ A, (N.lab i).length = len i)
    (hs : nTracesOn A rt kt len t = some trs) {W : List Step} (h : IsBlockWalk κ (N.lab t) W) : traceOf N W ∈ trs := by
  unfold nTracesOn at hs
  split at hs
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hcl, rfl⟩ := nScan_some hs
    obtain ⟨hk, hlast⟩ := recorded_iff.mpr h
    have hn := (kept_mem_nodes N hA hR hκ hlen hc.2 hc.1 hcl hk).1
    refine List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hn, ?_⟩, rfl⟩
    cases hW : W.getLast? with
    | none => rw [hW] at hlast; simp at hlast
    | some s =>
      rw [hW] at hlast
      simp only [Option.map_some', Option.some.injEq] at hlast
      simp [isDone, List.getLast?_map, hW, encS, hlast, encQ]
  · simp at hs

end complete

end Zimin.F42.BlockCatalogue
