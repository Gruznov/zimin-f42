import Zimin.F42.BlockWalks.WordPath
import Zimin.Certificates

/-!
# The transfer of the valid paths to a numerical graph (paper, Corollary 5.3 through a realization)

**A realization** (`Realizes κ Lam g tl N s t`) of the block graph `G` of Definition 5.1 (bound `κ`, weights `Lam`, `g`,
`tl`) in a numerical graph `N : Zimin.Certificates.Graph nv ne nr` with `START ↦ s`, `END ↦ t` gives vertex
numbers, injective on `START`, `END` and the vertices `in(z)`, `out(z)` of labels; resource numbers of labels, injective
on `𝒵`; and one numerical arc for each arc of `G`, with the numbers of its endpoints, resources only of its labels and a
weight at least its weight. The arcs of `G` are `GArc.IsArc κ`. `N` is arbitrary: only the fields of `Graph` and
the definitions `Walk`, `Valid`, `coverage`, `value` of `Zimin.Certificates` are used.

**The transfer** (`valid_transfer`). A valid path `P` of `G` (`ValidPath κ P`) is sent arc by arc to the list
`P.map R.arc`, a valid path of `N` from `s` to `t` (`N.Valid`):
* it is a walk from `s` to `t`: the endpoints of the arcs (`arc_src`, `arc_dst`, `vtx_start`, `vtx_finish`);
* no arc repeats: the sources of the arcs of `P` are its visited vertices but the last (`srcs_of_path`), distinct since
  `P` visits no vertex twice, and they are `START` or vertices of labels (`GArc.src_isLabel`), whose numbers are
  distinct (`vtx_inj`); so the numerical arcs have distinct sources;
* every resource is covered at most once: a resource of two numerical arcs of the path is the number of a label of
  each of the two arcs of `P` (`arc_labels`); the labels of arcs of `G` are in `𝒵` (`GArc.labels_minimal`), so it is one
  label (`res_inj`), of both arcs, and the label sets of distinct arcs of `P` are disjoint: it is one arc.

Its weight, the list sum of the form of `GraphCheck.Complete.upper`, is at least the value of `P` (`arc_weight`),
and equals `N.value` since no arc repeats (`graph_value_eq_sum`).

**Corollary 5.3 through a realization** (`length_le_of_realizes`): a bound `V` on the weights of the valid paths of `N`
from `s` to `t` bounds the value of every valid path of `G`, so (`reduction`) every `Z₄`-free binary word has length at
most `max(28, V)`. For the weighted graph that bound is `V = 18614` (`GraphCheck.Complete.upper`); the composition with
it is in `GraphBound`, and the realization `R` and the bounds `κ`, `Lam`, `g`, `tl` are supplied in `BlockCatalogue`
(`CoverTransfer`, `UpperOfCatalogue`).
-/

namespace Zimin.F42.BlockWalks
open Words

/-! ## Two facts about numerical graphs -/

/-- Without repeated arcs, `N.value`, the sum over the set of arcs, is the sum of the weights along the list. -/
theorem graph_value_eq_sum {nv ne nr : ℕ} (N : Certificates.Graph nv ne nr) {es : List (Fin ne)} (h : es.Nodup) :
    N.value es = (es.map N.weight).sum :=
  List.sum_toFinset _ h

/-- A resource carried by at most one arc of the list is covered at most once. -/
theorem graph_coverage_le_one {nv ne nr : ℕ} (N : Certificates.Graph nv ne nr) {es : List (Fin ne)} {r : Fin nr}
    (h : ∀ e ∈ es, ∀ e' ∈ es, r ∈ N.labels e → r ∈ N.labels e' → e = e') : N.coverage es r ≤ 1 := by
  by_cases hex : ∃ e ∈ es, r ∈ N.labels e
  · obtain ⟨e, he, hr⟩ := hex
    have h1 : N.coverage es r = if r ∈ N.labels e then 1 else 0 :=
      Finset.sum_eq_single_of_mem e (List.mem_toFinset.mpr he) fun b hb hbe =>
        if_neg fun hrb => hbe (h b (List.mem_toFinset.mp hb) e he hrb hr)
    have h2 : (if r ∈ N.labels e then (1 : ℤ) else 0) = 1 := if_pos hr
    omega
  · have h0 : N.coverage es r = 0 :=
      Finset.sum_eq_zero fun e he => if_neg fun hr => hex ⟨e, List.mem_toFinset.mp he, hr⟩
    omega

/-! ## The arcs of `G` -/

/-- The vertices that arcs of `G` can have as endpoints: START, END, and `in(z)`, `out(z)` of labels. -/
def Vtx.IsLabel : Vtx → Prop
  | .start => True
  | .finish => True
  | .inn z => FactorMinimal3 z
  | .out z => FactorMinimal3 z

theorem Vtx.isLabel_iff (x : Vtx) :
    x.IsLabel ↔ x = .start ∨ x = .finish ∨ ∃ z, FactorMinimal3 z ∧ (x = .inn z ∨ x = .out z) := by
  cases x <;> simp [Vtx.IsLabel]

namespace GArc

/-- A key `(a, b, S)` of `𝒦` is the key of a block walk with entry label `a`, exit label `b` and label set `S`. -/
theorem keys_walk {κ : Word → ℕ} {a b : Word} {S : Word → Prop} (h : Keys κ (a, some b, S)) :
    ∃ ω, IsBlockWalk κ a ω ∧ exitLabel ω = some b ∧ labelSet ω = S := by
  obtain ⟨x, ω, hw, hk⟩ := h
  simp only [key, Prod.mk.injEq] at hk
  obtain ⟨rfl, he, hS⟩ := hk
  exact ⟨ω, hw, he, hS⟩

/-- The source of an arc of `G` is `START` or a vertex of a label: the entry label of a block walk is the label of its
first state, the first label of a transition triple is a label (`IsTriple`), end arcs leave `out(y)` of a label. -/
theorem src_isLabel {κ : Word → ℕ} {j : GArc} (h : j.IsArc κ) : j.src.IsLabel := by
  cases j with
  | block a b S =>
    obtain ⟨ω, ⟨hhead, hall, -⟩, -, -⟩ := keys_walk h
    cases ω with
    | nil => simp at hhead
    | cons s ω =>
      simp at hhead
      have hs := (hall s (by simp)).1
      rw [hhead.1] at hs
      exact hs
  | triple y z lam => exact (show IsTriple y z lam from h).1
  | first z => trivial
  | last y => exact (show FactorMinimal3 y from h)

/-- The labels of an arc of `G` are labels: the label set of a block walk consists of the labels of its states; the
other arcs have no labels. -/
theorem labels_minimal {κ : Word → ℕ} {j : GArc} (h : j.IsArc κ) {u : Word} (hu : j.labels u) : FactorMinimal3 u := by
  cases j with
  | block a b S =>
    obtain ⟨ω, hw, -, rfl⟩ := keys_walk h
    obtain ⟨s, hs, rfl⟩ := (hu : labelSet ω u)
    exact (hw.2.1 s hs).1
  | triple y z lam => exact (hu : False).elim
  | first z => exact (hu : False).elim
  | last y => exact (hu : False).elim

end GArc

/-- The sources of the arcs of a path from `u` are its visited vertices but the last. -/
theorem srcs_of_path : ∀ {u v : Vtx} {P : List GArc}, IsPathFrom u P v → P.map GArc.src = (visits u P).dropLast
  | _, _, [], _ => rfl
  | u, _, j :: P, h => by
    have ih := srcs_of_path h.2
    show j.src :: P.map GArc.src = u :: (visits j.dst P).dropLast
    rw [ih, h.1]

/-- Two members of a pairwise related list are equal or related in one of the two orders. -/
theorem pairwise_mem {Rel : GArc → GArc → Prop} : ∀ {l : List GArc}, l.Pairwise Rel → ∀ {a b : GArc}, a ∈ l → b ∈ l →
    a = b ∨ Rel a b ∨ Rel b a
  | [], _, _, _, ha, _ => absurd ha (by simp)
  | x :: l, h, a, b, ha, hb => by
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (h.1 b hb'))
    · exact Or.inr (Or.inr (h.1 a ha'))
    · exact pairwise_mem h.2 ha' hb'

/-! ## Realizations -/

/-- A realization of the block graph of Definition 5.1 (bound `κ`, weights `Lam`, `g`, `tl`) in a numerical graph `N`
with `START ↦ s`, `END ↦ t`: vertex numbers, resource numbers of labels and one numerical arc for each arc of `G`. -/
structure Realizes (κ : Word → ℕ) (Lam : Word × Option Word × (Word → Prop) → ℕ) (g tl : Word → ℕ)
    {nv ne nr : ℕ} (N : Certificates.Graph nv ne nr) (s t : Fin nv) where
  vtx : Vtx → Fin nv
  vtx_start : vtx .start = s
  vtx_finish : vtx .finish = t
  vtx_inj : ∀ x y, x.IsLabel → y.IsLabel → vtx x = vtx y → x = y
  res : Word → Fin nr
  res_inj : ∀ u v, FactorMinimal3 u → FactorMinimal3 v → res u = res v → u = v
  arc : GArc → Fin ne
  arc_src : ∀ j, j.IsArc κ → N.src (arc j) = vtx j.src
  arc_dst : ∀ j, j.IsArc κ → N.dst (arc j) = vtx j.dst
  arc_labels : ∀ j, j.IsArc κ → ∀ r ∈ N.labels (arc j), ∃ u, j.labels u ∧ res u = r
  arc_weight : ∀ j, j.IsArc κ → (j.wt Lam g tl : ℤ) ≤ N.weight (arc j)

namespace Realizes

variable {κ : Word → ℕ} {Lam : Word × Option Word × (Word → Prop) → ℕ} {g tl : Word → ℕ} {nv ne nr : ℕ}
  {N : Certificates.Graph nv ne nr} {s t : Fin nv} (R : Realizes κ Lam g tl N s t)

/-- A path of arcs of `G` from `u` to `END` is sent to a walk of `N` from the number of `u` to `t`. -/
theorem walk {u : Vtx} {P : List GArc} (ha : ∀ j ∈ P, j.IsArc κ) (h : IsPathFrom u P .finish) :
    N.Walk (R.vtx u) t (P.map R.arc) := by
  induction P generalizing u with
  | nil =>
    have hu : u = .finish := h
    rw [hu, R.vtx_finish]
    exact Certificates.Graph.Walk.nil (G := N) t
  | cons j P ih =>
    have hj := ha j (by simp)
    have h1 := ih (fun j' hj' => ha j' (by simp [hj'])) h.2
    rw [← R.arc_dst j hj] at h1
    have h2 := Certificates.Graph.Walk.cons (G := N) (R.arc j) h1
    rw [R.arc_src j hj, h.1] at h2
    exact h2

/-- The numerical arcs of a path from `START` of arcs of `G` that visits no vertex twice are distinct: their sources are
the numbers of distinct vertices `START` or of labels. -/
theorem nodup {P : List GArc} (ha : ∀ j ∈ P, j.IsArc κ) (hp : IsPathFrom .start P .finish)
    (hv : (visits .start P).Nodup) : (P.map R.arc).Nodup := by
  have h1 : (P.map GArc.src).Nodup := by
    rw [srcs_of_path hp]
    exact hv.sublist (List.dropLast_sublist _)
  have h2 : ((P.map GArc.src).map R.vtx).Nodup := by
    refine h1.map_on fun x hx y hy hxy => R.vtx_inj x y ?_ ?_ hxy
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact GArc.src_isLabel (ha j hj)
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact GArc.src_isLabel (ha j hj)
  have h3 : (P.map R.arc).map N.src = (P.map GArc.src).map R.vtx := by
    simp only [List.map_map]
    exact List.map_congr_left fun j hj => R.arc_src j (ha j hj)
  have h4 : ((P.map R.arc).map N.src).Nodup := h3 ▸ h2
  exact List.Nodup.of_map N.src h4

/-- The numerical arcs of arcs of `G` with pairwise disjoint label sets cover every resource at most once. -/
theorem coverage_le {P : List GArc} (ha : ∀ j ∈ P, j.IsArc κ)
    (hd : P.Pairwise fun j j' => ∀ u, j.labels u → ¬ j'.labels u) (r : Fin nr) :
    N.coverage (P.map R.arc) r ≤ 1 := by
  refine graph_coverage_le_one N fun e he e' he' hr hr' => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
  obtain ⟨j', hj', rfl⟩ := List.mem_map.mp he'
  obtain ⟨u, hu, hur⟩ := R.arc_labels j (ha j hj) r hr
  obtain ⟨u', hu', hur'⟩ := R.arc_labels j' (ha j' hj') r hr'
  have huu : u = u' := R.res_inj u u' (GArc.labels_minimal (ha j hj) hu) (GArc.labels_minimal (ha j' hj') hu')
    (hur.trans hur'.symm)
  subst huu
  rcases pairwise_mem hd hj hj' with heq | hdis | hdis
  · rw [heq]
  · exact absurd hu' (hdis u hu)
  · exact absurd hu (hdis u hu')

/-- The weight of the numerical arcs is at least the value of the arcs of `G`. -/
theorem weight_le {P : List GArc} (ha : ∀ j ∈ P, j.IsArc κ) :
    (value Lam g tl P : ℤ) ≤ ((P.map R.arc).map N.weight).sum := by
  induction P with
  | nil => simp [value]
  | cons j P ih =>
    have h1 := R.arc_weight j (ha j (by simp))
    have h2 := ih fun j' hj' => ha j' (by simp [hj'])
    simp only [value, List.map_cons, List.sum_cons, Nat.cast_add] at h2 ⊢
    omega

end Realizes

/-! ## The transfer and Corollary 5.3 through a realization -/

/-- The transfer: a valid path of `G` gives a valid path of `N` from `s` to `t` of at least the same value; its weight
is the list sum, the form of `GraphCheck.Complete.upper`, and equals `N.value` since no arc repeats. -/
theorem valid_transfer {κ : Word → ℕ} {Lam : Word × Option Word × (Word → Prop) → ℕ} {g tl : Word → ℕ}
    {nv ne nr : ℕ} {N : Certificates.Graph nv ne nr} {s t : Fin nv} (R : Realizes κ Lam g tl N s t)
    {P : List GArc} (hP : ValidPath κ P) :
    N.Valid s t (P.map R.arc) ∧ (value Lam g tl P : ℤ) ≤ ((P.map R.arc).map N.weight).sum ∧
      N.value (P.map R.arc) = ((P.map R.arc).map N.weight).sum := by
  obtain ⟨ha, hp, hv, hd⟩ := hP
  have hw := R.walk ha hp
  rw [R.vtx_start] at hw
  have hn := R.nodup ha hp hv
  exact ⟨⟨hw, hn, R.coverage_le ha hd⟩, R.weight_le ha, graph_value_eq_sum N hn⟩

/-- Corollary 5.3 through a realization: a bound `V` on the weights of the valid paths of `N` bounds the length of every
`Z₄`-free word by `max(28, V)`, given the bounds on `κ`, `Lam`, `g`, `tl` and the length bound `28` of the `Z₃`-free
words (`h28`). -/
theorem length_le_of_realizes {κ : Word → ℕ} {Lam : Word × Option Word × (Word → Prop) → ℕ} {g tl : Word → ℕ}
    {nv ne nr : ℕ} {N : Certificates.Graph nv ne nr} {s t : Fin nv} (R : Realizes κ Lam g tl N s t)
    (hκ : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κ z)
    (hLam : ∀ x ω, IsBlockWalk κ x ω → advance ω ≤ Lam (key x ω))
    (hg : ∀ z, FactorMinimal3 z → ∀ B, Boundary3 B → ShortestSuffix3 B z → B.length - z.length + 1 ≤ g z)
    (ht : ∀ z, FactorMinimal3 z → ∀ u, Free 3 u → z.tail <+: u → u.length ≤ tl z)
    {V : ℤ} (hV : ∀ es, N.Valid s t es → (es.map N.weight).sum ≤ V)
    (h28 : ∀ w : Word, Free 3 w → w.length ≤ 28) :
    ∀ W : Word, Free 4 W → (W.length : ℤ) ≤ max 28 V := by
  have hV' : ∀ P, ValidPath κ P → value Lam g tl P ≤ V.toNat := fun P hP => by
    obtain ⟨hv, hle, -⟩ := valid_transfer R hP
    have := hV _ hv
    omega
  intro W hW
  have := reduction hκ hLam hg ht hV' h28 W hW
  omega

end Zimin.F42.BlockWalks
