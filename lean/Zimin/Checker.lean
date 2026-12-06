import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

namespace Zimin.Checker
/-- Explicit balanced lookup tree; branch key is the left interval length. -/
inductive Tree (α : Type) where
  | leaf : α → Tree α
  | node : Nat → Tree α → Tree α → Tree α
  deriving Repr

def Tree.get (t : Tree α) (i : Nat) : α :=
  match t with
  | .leaf a => a
  | .node n l r => if i < n then l.get i else r.get (i-n)

def Tree.all (t : Tree α) (p : α → Bool) : Bool :=
  match t with
  | .leaf a => p a
  | .node _ l r => l.all p && r.all p

theorem Tree.nonneg_sound {t : Tree Int}
    (h : t.all (fun p => decide (0 ≤ p)) = true) : ∀ i, 0 ≤ t.get i := by
  induction t with
  | leaf a => simpa [Tree.all, Tree.get] using h
  | node n l r ihl ihr =>
    simp only [Tree.all, Bool.and_eq_true] at h
    intro i
    simp only [Tree.get]
    split
    · exact ihl h.1 i
    · exact ihr h.2 (i-n)

/-- Size bounds the intended domain; get is total, including outside it. -/
structure Values (α : Type) where
  size : Nat
  tree : Tree α
  deriving Repr

def Values.get (v : Values α) (i : Nat) := v.tree.get i

structure Table where
  scale : Int
  potential : Values Int
  price : Values Int
  deriving Repr

structure Arc where
  id : Nat
  src : Nat
  dst : Nat
  weight : Int
  labels : List Nat
  deriving Repr

def reduced (d : Table) (e : Arc) : Int :=
  d.potential.get e.dst - d.potential.get e.src +
    (e.labels.map (fun t => d.price.get t)).sum - d.scale * e.weight

def slack (d : Table) (e : Arc) : Int := max (reduced d e) 0

def TablesOK (d₀ d₁ : Table) (cut : Values Bool) : Prop :=
  0 < d₀.scale ∧ 0 < d₁.scale ∧
  d₀.potential.size = cut.size ∧ d₁.potential.size = cut.size ∧
  d₀.price.size = d₁.price.size ∧
  (∀ i, 0 ≤ d₀.price.get i) ∧ (∀ i, 0 ≤ d₁.price.get i)

/-- Boolean traversal avoids constructing a large quantified Decidable proof. -/
def tablesCheck (d₀ d₁ : Table) (cut : Values Bool) : Bool :=
  decide (0 < d₀.scale) && decide (0 < d₁.scale) &&
  decide (d₀.potential.size = cut.size) && decide (d₁.potential.size = cut.size) &&
  decide (d₀.price.size = d₁.price.size) &&
  d₀.price.tree.all (fun p => decide (0 ≤ p)) &&
  d₁.price.tree.all (fun p => decide (0 ≤ p))

theorem tables_sound (h : tablesCheck d₀ d₁ cut = true) : TablesOK d₀ d₁ cut := by
  simp only [tablesCheck, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  rcases h with ⟨h₀, h₁, hs₀, hs₁, hp, hn₀, hn₁⟩
  exact ⟨h₀, h₁, hs₀, hs₁, hp, Tree.nonneg_sound hn₀, Tree.nonneg_sound hn₁⟩

def Enters (cut : Values Bool) (e : Arc) : Prop :=
  cut.get e.src = false ∧ cut.get e.dst = true
instance : Decidable (Enters cut e) := inferInstanceAs (Decidable (_ ∧ _))

def ArcOK (d₀ d₁ : Table) (cut : Values Bool) (e : Arc) : Prop :=
  e.src < cut.size ∧ e.dst < cut.size ∧ 0 ≤ e.weight ∧
  (∀ t ∈ e.labels, t < d₀.price.size) ∧ e.labels.Nodup ∧
  (Enters cut e → 1 < slack d₀ e ∨ 100000083 < slack d₁ e)
instance : Decidable (ArcOK d₀ d₁ cut e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def check (d₀ d₁ : Table) (cut : Values Bool) (arcs : List Arc) : Bool :=
  tablesCheck d₀ d₁ cut && arcs.all (fun e => decide (ArcOK d₀ d₁ cut e))

/-- A passed `check` gives the properties of the tables and of every given record; the reduced costs are computed
from the records. -/
theorem check_sound (h : check d₀ d₁ cut arcs = true) :
    TablesOK d₀ d₁ cut ∧ ∀ e ∈ arcs, ArcOK d₀ d₁ cut e := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨tables_sound h.1, by simpa [List.all_eq_true] using h.2⟩

theorem checked_cut (h : check d₀ d₁ cut arcs = true) (he : e ∈ arcs)
    (hin : Enters cut e) :
    1 < slack d₀ e ∨ 100000083 < slack d₁ e :=
  ((check_sound h).2 e he).2.2.2.2.2 hin

end Zimin.Checker
