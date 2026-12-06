import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega

namespace Zimin.Certificates
open scoped BigOperators

/-- Edge IDs are independent of endpoints, hence parallel arcs are retained. -/
structure Graph (nv ne nr : ℕ) where
  src : Fin ne → Fin nv
  dst : Fin ne → Fin nv
  weight : Fin ne → ℤ
  labels : Fin ne → Finset (Fin nr)

namespace Graph
variable {nv ne nr : ℕ} (G : Graph nv ne nr)

inductive Walk : Fin nv → Fin nv → List (Fin ne) → Prop
  | nil (v) : Walk v v []
  | cons (e) {v es} : Walk (G.dst e) v es → Walk (G.src e) v (e :: es)

def coverage (es : List (Fin ne)) (t : Fin nr) : ℤ :=
  ∑ e ∈ es.toFinset, if t ∈ G.labels e then 1 else 0

structure Valid (a b : Fin nv) (es : List (Fin ne)) : Prop where
  walk : G.Walk a b es
  noEdgeReuse : es.Nodup
  /-- Each resource appears on at most one selected edge. -/
  disjoint : ∀ t, G.coverage es t ≤ 1

structure Table where
  potential : Fin nv → ℤ
  price : Fin nr → ℤ
  nonnegative : ∀ t, 0 ≤ price t
  scale : ℤ
  positive : 0 < scale

variable (D : Table (nv := nv) (nr := nr))

def coefficient (e : Fin ne) : ℤ :=
  D.potential (G.dst e) - D.potential (G.src e) +
    ∑ t, if t ∈ G.labels e then D.price t else 0
def reduced (e : Fin ne) : ℤ := G.coefficient D e - D.scale * G.weight e
def slack (e : Fin ne) : ℤ := max (G.reduced D e) 0
def omission (e : Fin ne) : ℤ := max (-G.reduced D e) 0
def value (es : List (Fin ne)) : ℤ := ∑ e ∈ es.toFinset, G.weight e
def phi (a b : Fin nv) : ℤ :=
  D.potential b - D.potential a + ∑ t, D.price t + ∑ e, G.omission D e
def loss (es : List (Fin ne)) : ℤ :=
  (∑ t, D.price t * (1 - G.coverage es t)) +
  (∑ e ∈ Finset.univ \ es.toFinset, G.omission D e) +
  ∑ e ∈ es.toFinset, G.slack D e

theorem telescope {a b es} (h : G.Walk a b es) :
    (es.map fun e => D.potential (G.dst e) - D.potential (G.src e)).sum =
      D.potential b - D.potential a := by
  induction h with
  | nil => simp
  | cons e _ ih => simp only [List.map_cons, List.sum_cons]; omega

theorem coefficient_sum {a b es} (h : G.Valid a b es) :
    (∑ e ∈ es.toFinset, G.coefficient D e) =
      D.potential b - D.potential a + ∑ t, D.price t * G.coverage es t := by
  have ht : (∑ e ∈ es.toFinset, (D.potential (G.dst e) - D.potential (G.src e))) =
      D.potential b - D.potential a := by
    rw [List.sum_toFinset _ h.noEdgeReuse]
    exact G.telescope D h.walk
  simp only [coefficient, Finset.sum_add_distrib, ht]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [coverage, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> simp

/-- Lemma 6.2: boundary potentials survive; internal potentials telescope from Walk. -/
theorem loss_identity {a b es} (h : G.Valid a b es) :
    D.scale * G.value es = G.phi D a b - G.loss D es := by
  have hr : ∀ e, G.slack D e - G.omission D e = G.reduced D e := by
    intro e
    unfold slack omission
    omega
  have hs : (∑ e ∈ es.toFinset, G.slack D e) -
      (∑ e ∈ es.toFinset, G.omission D e) =
      (∑ e ∈ es.toFinset, G.coefficient D e) - D.scale * G.value es := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hr, reduced]
    rw [Finset.sum_sub_distrib]
    simp [value, Finset.mul_sum]
  rw [G.coefficient_sum D h] at hs
  unfold phi loss
  have hw := Finset.sum_sdiff (f := G.omission D) (Finset.subset_univ es.toFinset)
  have hu : (∑ t, D.price t * (1 - G.coverage es t)) =
      (∑ t, D.price t) - ∑ t, D.price t * G.coverage es t := by
    simp [mul_sub, Finset.sum_sub_distrib]
  rw [hu]
  omega

theorem loss_nonnegative {a b es} (h : G.Valid a b es) : 0 ≤ G.loss D es := by
  unfold loss
  have hu : 0 ≤ ∑ t, D.price t * (1 - G.coverage es t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (D.nonnegative t) (by have := h.disjoint t; omega)
  have hw : 0 ≤ ∑ e ∈ Finset.univ \ es.toFinset, G.omission D e :=
    Finset.sum_nonneg fun e _ => le_max_right _ _
  have hs : 0 ≤ ∑ e ∈ es.toFinset, G.slack D e :=
    Finset.sum_nonneg fun e _ => le_max_right _ _
  omega

theorem used_slack_le_loss {a b es} (h : G.Valid a b es) (he : e ∈ es) :
    G.slack D e ≤ G.loss D es := by
  have hs : G.slack D e ≤ ∑ j ∈ es.toFinset, G.slack D j :=
    Finset.single_le_sum (fun j _ => le_max_right _ _) (List.mem_toFinset.mpr he)
  have hu : 0 ≤ ∑ t, D.price t * (1 - G.coverage es t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (D.nonnegative t) (by have := h.disjoint t; omega)
  have hw : 0 ≤ ∑ j ∈ Finset.univ \ es.toFinset, G.omission D j :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  unfold loss
  omega

theorem omitted_le_loss {a b es} (h : G.Valid a b es) (he : e ∉ es) :
    G.omission D e ≤ G.loss D es := by
  have he' : e ∈ (Finset.univ \ es.toFinset : Finset (Fin ne)) := by simp [he]
  have hw : G.omission D e ≤ ∑ j ∈ Finset.univ \ es.toFinset, G.omission D j :=
    Finset.single_le_sum (f := G.omission D) (fun j _ => le_max_right _ _) he'
  have hu : 0 ≤ ∑ t, D.price t * (1 - G.coverage es t) :=
    Finset.sum_nonneg fun t _ => mul_nonneg (D.nonnegative t) (by have := h.disjoint t; omega)
  have hs : 0 ≤ ∑ j ∈ es.toFinset, G.slack D j :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  unfold loss
  omega

theorem uncovered_le_loss {a b es t} (h : G.Valid a b es)
    (ht : G.coverage es t = 0) : D.price t ≤ G.loss D es := by
  have hu : D.price t * (1 - G.coverage es t) ≤
      ∑ k, D.price k * (1 - G.coverage es k) :=
    Finset.single_le_sum
      (fun k _ => mul_nonneg (D.nonnegative k) (by have := h.disjoint k; omega))
      (Finset.mem_univ t)
  have hw : 0 ≤ ∑ j ∈ Finset.univ \ es.toFinset, G.omission D j :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  have hs : 0 ≤ ∑ j ∈ es.toFinset, G.slack D j :=
    Finset.sum_nonneg fun j _ => le_max_right _ _
  simp only [ht, sub_zero, mul_one] at hu
  unfold loss
  omega

theorem budget {a b es V} (h : G.Valid a b es) (hv : V ≤ G.value es) :
    G.loss D es ≤ G.phi D a b - D.scale * V := by
  have hid := G.loss_identity D h
  have := mul_le_mul_of_nonneg_left hv (le_of_lt D.positive)
  omega

theorem scaled_bound {a b es} (h : G.Valid a b es) :
    D.scale * G.value es ≤ G.phi D a b := by
  have := G.loss_identity D h
  have := G.loss_nonnegative D h
  omega

theorem necessary_conditions {a b es V} (h : G.Valid a b es) (hv : V ≤ G.value es) :
    (∀ e ∈ es, G.slack D e ≤ G.phi D a b - D.scale * V) ∧
    (∀ e, G.phi D a b - D.scale * V < G.omission D e → e ∈ es) ∧
    (∀ t, G.phi D a b - D.scale * V < D.price t → G.coverage es t ≠ 0) := by
  have hb := G.budget D h hv
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    exact le_trans (G.used_slack_le_loss D h he) hb
  · intro e he
    by_contra hn
    have := G.omitted_le_loss D h hn
    omega
  · intro t ht hn
    have := G.uncovered_le_loss D h hn
    omega

theorem walk_stays_outside {a b es} (h : G.Walk a b es) (U : Set (Fin nv))
    (ha : a ∉ U)
    (closed : ∀ e ∈ es, G.src e ∉ U → G.dst e ∉ U) :
    ∀ e ∈ es, G.src e ∉ U := by
  induction h with
  | nil => simp
  | cons e h ih =>
    intro j hj
    simp only [List.mem_cons] at hj
    rcases hj with rfl | hj
    · exact ha
    · exact ih (closed e (by simp) ha)
        (fun k hk => closed k (by simp [hk])) j hj

/-- Lemma 6.3 with a mandatory edge from either certificate; budgets are separate. -/
theorem two_certificate_cut {a b es V} (h : G.Valid a b es)
    (D₂ : Table (nv := nv) (nr := nr)) (U : Set (Fin nv)) (e₀ : Fin ne)
    (start_out : a ∉ U) (forced_tail : G.src e₀ ∈ U)
    (forced : G.phi D a b - D.scale * V < G.omission D e₀ ∨
      G.phi D₂ a b - D₂.scale * V < G.omission D₂ e₀)
    (cut : ∀ e, G.src e ∉ U → G.dst e ∈ U →
      G.phi D a b - D.scale * V < G.slack D e ∨
      G.phi D₂ a b - D₂.scale * V < G.slack D₂ e) :
    G.value es ≤ V - 1 := by
  by_contra hv
  have hv : V ≤ G.value es := by omega
  have hb := G.budget D h hv
  have hb₂ := G.budget D₂ h hv
  have he₀ : e₀ ∈ es := by
    by_contra hn
    have h₀ := G.omitted_le_loss D h hn
    have h₂ := G.omitted_le_loss D₂ h hn
    rcases forced with hf | hf <;> omega
  have closed : ∀ e ∈ es, G.src e ∉ U → G.dst e ∉ U := by
    intro e he hout hin
    have h₁ := G.used_slack_le_loss D h he
    have h₂ := G.used_slack_le_loss D₂ h he
    rcases cut e hout hin with hc | hc <;> omega
  exact (G.walk_stays_outside h.walk U start_out closed e₀ he₀) forced_tail

end Graph
end Zimin.Certificates
