import Zimin.Checker
import Zimin.Certificates
import Mathlib.Algebra.BigOperators.Fin

/-!
From a list of arc records to a graph of `Certificates`, and the certificate lemmas restated for the records.
The graph has one edge for each position of the list; `Arc.id` is carried along and is not used as a key.
Nothing here concerns words.
-/
namespace Zimin.Bridge
open scoped BigOperators
open Checker Certificates

structure Shape (nv nr : Nat) (arcs : List Arc) : Prop where
  src : ∀ e ∈ arcs, e.src < nv
  dst : ∀ e ∈ arcs, e.dst < nv
  labels : ∀ e ∈ arcs, ∀ t ∈ e.labels, t < nr
  nodup : ∀ e ∈ arcs, e.labels.Nodup

variable {nv nr : Nat} {arcs : List Arc}

def graph (h : Shape nv nr arcs) : Graph nv arcs.length nr where
  src i := ⟨(arcs.get i).src, h.src _ (List.get_mem _ _)⟩
  dst i := ⟨(arcs.get i).dst, h.dst _ (List.get_mem _ _)⟩
  weight i := (arcs.get i).weight
  labels i := Finset.univ.filter (fun t => t.val ∈ (arcs.get i).labels)

def externalId (i : Fin arcs.length) : Nat := (arcs.get i).id

theorem edge_fields (h : Shape nv nr arcs) (i : Fin arcs.length) :
    ((graph h).src i).val = (arcs.get i).src ∧
    ((graph h).dst i).val = (arcs.get i).dst ∧
    (graph h).weight i = (arcs.get i).weight ∧ externalId i = (arcs.get i).id :=
  ⟨rfl, rfl, rfl, rfl⟩

@[simp] theorem mem_labels (h : Shape nv nr arcs) (i : Fin arcs.length) (t : Fin nr) :
    t ∈ (graph h).labels i ↔ t.val ∈ (arcs.get i).labels := by simp [graph]

/-- For a list of numbers below `nr` without repetitions, the sum over the elements of `Fin nr` that occur in the
list is the sum over the list. -/
theorem label_sum (ls : List Nat) (hn : ls.Nodup) (hb : ∀ t ∈ ls, t < nr)
    (p : Nat → Int) :
    (∑ t : Fin nr, if t.val ∈ ls then p t.val else 0) = (ls.map p).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    rcases List.nodup_cons.mp hn with ⟨ha, hn⟩
    have hab : a < nr := hb a (by simp)
    let fa : Fin nr := ⟨a, hab⟩
    have step : (∑ t : Fin nr, if t.val ∈ a :: ls then p t.val else 0) =
        p a + ∑ t : Fin nr, if t.val ∈ ls then p t.val else 0 := by
      calc
        _ = ∑ t : Fin nr, ((if t = fa then p a else 0) +
              (if t.val ∈ ls then p t.val else 0)) := by
          apply Finset.sum_congr rfl
          intro t _
          by_cases he : t = fa
          · subst t; simp [fa, ha]
          · have ht : t.val ≠ a := fun ht => he (Fin.ext ht)
            simp [List.mem_cons, he, ht]
        _ = _ := by rw [Finset.sum_add_distrib]; simp
    rw [step, ih hn (fun t ht => hb t (by simp [ht]))]
    rfl

def table (d : Checker.Table) (hv : d.potential.size = nv) (hr : d.price.size = nr)
    (hp : 0 < d.scale) (hn : ∀ i, 0 ≤ d.price.get i) : Graph.Table (nv := nv) (nr := nr) where
  potential v := d.potential.get v.val
  price t := d.price.get t.val
  nonnegative t := hn t.val
  scale := d.scale
  positive := hp

variable (h : Shape nv nr arcs) (d : Checker.Table)
  (hv : d.potential.size = nv) (hr : d.price.size = nr)
  (hp : 0 < d.scale) (hn : ∀ i, 0 ≤ d.price.get i)

/-- The table holds the stored potentials and prices, read at indices within the declared sizes. -/
theorem table_reads (v : Fin nv) (t : Fin nr) :
    (table d hv hr hp hn).potential v = d.potential.get v.val ∧
    (table d hv hr hp hn).price t = d.price.get t.val ∧
    v.val < d.potential.size ∧ t.val < d.price.size := by
  exact ⟨rfl, rfl, hv ▸ v.isLt, hr ▸ t.isLt⟩

def coefficient (d : Checker.Table) (e : Arc) : Int :=
  d.potential.get e.dst - d.potential.get e.src + (e.labels.map d.price.get).sum

def omission (d : Checker.Table) (e : Arc) : Int := max (-Checker.reduced d e) 0

theorem coefficient_eq (i : Fin arcs.length) :
    (graph h).coefficient (table d hv hr hp hn) i = coefficient d (arcs.get i) := by
  unfold Graph.coefficient coefficient
  simp only [table, graph, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [label_sum _ (h.nodup _ (List.get_mem _ _)) (h.labels _ (List.get_mem _ _))]

theorem reduced_eq (i : Fin arcs.length) :
    (graph h).reduced (table d hv hr hp hn) i = Checker.reduced d (arcs.get i) := by
  rw [Graph.reduced, coefficient_eq]
  rfl

theorem slack_eq (i : Fin arcs.length) :
    (graph h).slack (table d hv hr hp hn) i = Checker.slack d (arcs.get i) := by
  unfold Graph.slack Checker.slack
  rw [reduced_eq]

theorem omission_eq (i : Fin arcs.length) :
    (graph h).omission (table d hv hr hp hn) i = omission d (arcs.get i) := by
  unfold Graph.omission omission
  rw [reduced_eq]

/-- A sum over all positions of the list of arcs is the sum over the list. -/
theorem sum_records (f : Arc → Int) :
    (∑ i : Fin arcs.length, f (arcs.get i)) = (arcs.map f).sum := by
  rw [← Fin.sum_ofFn]
  congr 1
  simpa using List.ofFn_getElem_eq_map arcs f

def phi (d : Checker.Table) (arcs : List Arc) (a b : Nat) : Int :=
  d.potential.get b - d.potential.get a +
    (List.ofFn (fun t : Fin d.price.size => d.price.get t.val)).sum +
    (arcs.map (omission d)).sum

/-- `Graph.phi` of the constructed graph is `phi` of the records: the two boundary potentials, the sum of all
prices and the omissions of all arcs of the list. -/
theorem phi_eq (a b : Fin nv) :
    (graph h).phi (table d hv hr hp hn) a b = phi d arcs a.val b.val := by
  unfold Graph.phi phi
  simp_rw [omission_eq h d hv hr hp hn]
  simp only [table]
  rw [sum_records, Fin.sum_ofFn]
  subst nr
  rfl

theorem omission_append (xs ys : List Arc) :
    ((xs ++ ys).map (omission d)).sum =
      (xs.map (omission d)).sum + (ys.map (omission d)).sum := by simp

/-- The value of a list of edges without repetitions is the sum of the weights of their records. -/
theorem value_eq (es : List (Fin arcs.length)) (he : es.Nodup) :
    (graph h).value es = (es.map (fun i => (arcs.get i).weight)).sum := by
  exact List.sum_toFinset _ he

theorem coverage_eq (es : List (Fin arcs.length)) (he : es.Nodup) (t : Fin nr) :
    (graph h).coverage es t =
      (es.map (fun i => if t.val ∈ (arcs.get i).labels then (1 : Int) else 0)).sum := by
  unfold Graph.coverage
  simp_rw [mem_labels]
  exact List.sum_toFinset _ he

/-- The loss of a list of edges `es`, from the records: the sum over the resources `t` of `price t * (1 - c t)`, where
`c t` is the number of entries of `es` whose record has the label `t`; the omissions of the arcs that are not in `es`;
and the slacks of the entries of `es`. On a valid path every `c t` is 0 or 1, and the first term is the sum of the
prices of the resources not covered. -/
def loss (d : Checker.Table) (arcs : List Arc) (es : List (Fin arcs.length)) : Int :=
  (∑ t : Fin d.price.size, d.price.get t.val *
    (1 - (es.map (fun i => if t.val ∈ (arcs.get i).labels then (1 : Int) else 0)).sum)) +
  (∑ i : Fin arcs.length, if i ∈ es then 0 else omission d (arcs.get i)) +
  (es.map (fun i => Checker.slack d (arcs.get i))).sum

theorem loss_eq (es : List (Fin arcs.length)) (he : es.Nodup) :
    (graph h).loss (table d hv hr hp hn) es = loss d arcs es := by
  unfold Graph.loss loss
  simp_rw [coverage_eq h es he, omission_eq h d hv hr hp hn,
    slack_eq h d hv hr hp hn]
  rw [List.sum_toFinset _ he]
  subst nr
  simp only [Finset.sdiff_eq_filter, Finset.sum_filter, List.mem_toFinset, ite_not]
  rfl

include hv hr hp hn in
/-- Lemma 6.2 for the records: on a valid path, scale times weight equals `phi` minus the loss. -/
theorem loss_identity {a b es} (valid : (graph h).Valid a b es) :
    d.scale * (es.map (fun i => (arcs.get i).weight)).sum =
      phi d arcs a.val b.val - loss d arcs es := by
  have hi := (graph h).loss_identity (table d hv hr hp hn) valid
  rw [value_eq h es valid.noEdgeReuse, phi_eq, loss_eq h d hv hr hp hn es valid.noEdgeReuse] at hi
  exact hi

variable {d0 d1 : Checker.Table} {cut : Values Bool}

def shape_of_check (hc : check d0 d1 cut arcs = true) : Shape cut.size d0.price.size arcs where
  src e he := ((check_sound hc).2 e he).1
  dst e he := ((check_sound hc).2 e he).2.1
  labels e he := ((check_sound hc).2 e he).2.2.2.1
  nodup e he := ((check_sound hc).2 e he).2.2.2.2.1

def table0 (ht : TablesOK d0 d1 cut) := table d0 ht.2.2.1 rfl ht.1 ht.2.2.2.2.2.1

def table1 (ht : TablesOK d0 d1 cut) := table d1 ht.2.2.2.1 ht.2.2.2.2.1.symm ht.2.1 ht.2.2.2.2.2.2

def cutSet (cut : Values Bool) : Set (Fin cut.size) := {v | cut.get v.val = true}

theorem enters_iff (hs : Shape cut.size nr arcs) (i : Fin arcs.length) :
    Enters cut (arcs.get i) ↔ (graph hs).src i ∉ cutSet cut ∧ (graph hs).dst i ∈ cutSet cut := by
  simp [Enters, graph, cutSet]

/-- Every edge of the constructed graph that enters the cut has, for one of the two tables, a slack above the
budget of that table. -/
theorem checked_cut (hc : check d0 d1 cut arcs = true) (i : Fin arcs.length)
    (hs : (graph (shape_of_check hc)).src i ∉ cutSet cut)
    (hd : (graph (shape_of_check hc)).dst i ∈ cutSet cut) :
    1 < (graph (shape_of_check hc)).slack (table0 (check_sound hc).1) i ∨
    100000083 < (graph (shape_of_check hc)).slack (table1 (check_sound hc).1) i := by
  unfold table0 table1
  rw [slack_eq, slack_eq]
  exact Checker.checked_cut hc (List.get_mem _ _) ((enters_iff _ _).mpr ⟨hs, hd⟩)

/-- A passed `check` also gives nonnegative weights; this is not part of `Shape`. -/
theorem checked_weight (hc : check d0 d1 cut arcs = true) (i : Fin arcs.length) :
    0 ≤ (graph (shape_of_check hc)).weight i :=
  ((check_sound hc).2 _ (List.get_mem _ _)).2.2.1

/-- The positions enumerate exactly the given list, with multiplicities. -/
theorem positions_cover : List.ofFn arcs.get = arcs := List.ofFn_get arcs

/-- The bound from a passed `check`. The two numerical budgets are premises (`budget0`, `budget1`); the cut
inequalities come from `check`, and the potentials of both endpoints enter `phi`. -/
theorem bound_of_checked (hc : check d0 d1 cut arcs = true)
    {a b : Fin cut.size} {es : List (Fin arcs.length)} {V : Int}
    (valid : (graph (shape_of_check hc)).Valid a b es) (j : Fin arcs.length)
    (start_out : a ∉ cutSet cut)
    (tail_in : (graph (shape_of_check hc)).src j ∈ cutSet cut)
    (budget0 : phi d0 arcs a.val b.val - d0.scale * V ≤ 1)
    (budget1 : phi d1 arcs a.val b.val - d1.scale * V ≤ 100000083)
    (mandatory : phi d0 arcs a.val b.val - d0.scale * V < omission d0 (arcs.get j)) :
    (es.map (fun i => (arcs.get i).weight)).sum ≤ V - 1 := by
  let hs := shape_of_check hc
  let ht := (check_sound hc).1
  have p0 := phi_eq hs d0 ht.2.2.1 rfl ht.1 ht.2.2.2.2.2.1 a b
  have p1 := phi_eq hs d1 ht.2.2.2.1 ht.2.2.2.2.1.symm ht.2.1 ht.2.2.2.2.2.2 a b
  have om := omission_eq hs d0 ht.2.2.1 rfl ht.1 ht.2.2.2.2.2.1 j
  have mandatory' : (graph hs).phi (table0 ht) a b - d0.scale * V <
      (graph hs).omission (table0 ht) j := by
    change (graph hs).phi (table d0 _ _ _ _) a b - _ <
      (graph hs).omission (table d0 _ _ _ _) j
    rw [p0, om]
    exact mandatory
  have result := (graph hs).two_certificate_cut (table0 ht) valid (table1 ht)
    (cutSet cut) j start_out tail_in (Or.inl mandatory') (by
      intro i hout hin
      have ci := checked_cut hc i hout hin
      change 1 < (graph hs).slack (table0 ht) i ∨
        100000083 < (graph hs).slack (table1 ht) i at ci
      change (graph hs).phi (table0 ht) a b - d0.scale * V < _ ∨
        (graph hs).phi (table1 ht) a b - d1.scale * V < _
      change (graph hs).phi (table d0 _ _ _ _) a b - _ < _ ∨
        (graph hs).phi (table d1 _ _ _ _) a b - _ < _
      rw [p0, p1]
      rcases ci with ci | ci
      · exact Or.inl (lt_of_le_of_lt budget0 ci)
      · exact Or.inr (lt_of_le_of_lt budget1 ci))
  rwa [value_eq hs es valid.noEdgeReuse] at result

end Zimin.Bridge
