import Zimin.Checker

/-! Finite numeric views of the four families of arcs of the exported weighted graph. -/

namespace Zimin.F42.LabelGraph

/-- Observable fields of an arc. A position's separate external ID is certified by `Full.ids`. -/
structure Row where
  src : Nat
  dst : Nat
  weight : Int
  labels : List Nat
  deriving DecidableEq, Repr

def toRow (e : Zimin.Checker.Arc) : Row := ⟨e.src, e.dst, e.weight, e.labels⟩

def tripleRow (x : Nat × Nat × Nat) : Row := ⟨3502 + x.1, x.2.1, (x.2.2 : Int), []⟩
def startRow (t w : Nat) : Row := ⟨7004, t, (w : Int), []⟩
def endRow (t w : Nat) : Row := ⟨3502 + t, 7005, (w : Int), []⟩

def blockOK (r : Row) : Bool :=
  decide ((r.src < 3502 ∧ 3502 ≤ r.dst ∧ r.dst < 7004 ∧
    r.src ∈ r.labels ∧ r.dst - 3502 ∈ r.labels) ∧
    r.labels.all (fun t => decide (t < 3502)) = true ∧ r.labels.Nodup)

theorem blockOK_sound {r : Row} (h : blockOK r = true) :
    (r.src < 3502 ∧ 3502 ≤ r.dst ∧ r.dst < 7004 ∧ r.src ∈ r.labels ∧ r.dst - 3502 ∈ r.labels) ∧
    (∀ k ∈ r.labels, k < 3502) ∧ r.labels.Nodup := by
  unfold blockOK at h
  obtain ⟨shape, bounds, distinct⟩ := of_decide_eq_true h
  exact ⟨shape, fun k hk => of_decide_eq_true (List.all_eq_true.mp bounds k hk), distinct⟩

/-- Number a weight list starting at a supplied rank so adjacent pieces can be joined. -/
def weightRows (f : Nat → Nat → Row) (k : Nat) : List Nat → List Row
  | [] => []
  | a :: as => f k a :: weightRows f (k+1) as

theorem weightRows_append (f : Nat → Nat → Row) (k : Nat) (xs ys : List Nat) :
    weightRows f k (xs ++ ys) = weightRows f k xs ++ weightRows f (k + xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [weightRows]
  | cons x xs ih => simp [weightRows, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

@[simp] theorem weightRows_length (f : Nat → Nat → Row) (k : Nat) (xs : List Nat) :
    (weightRows f k xs).length = xs.length := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih => simp [weightRows, ih]

theorem weightRows_getElem (f : Nat → Nat → Row) (k : Nat) (xs : List Nat) (i : Nat)
    (h : i < (weightRows f k xs).length) :
    (weightRows f k xs)[i] = f (k+i) (xs.getD i 0) := by
  induction xs generalizing k i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi : i < (weightRows f (k+1) xs).length := Nat.lt_of_succ_lt_succ h
      change (weightRows f (k+1) xs)[i]'hi = f (k+(i+1)) (xs.getD i 0)
      simpa only [Nat.add_assoc, Nat.add_comm 1 i] using ih (k+1) i hi

theorem weightRows_range (f : Nat → Nat → Row) (ws : List Nat) :
    weightRows f 0 ws = (List.range ws.length).map (fun i => f i (ws.getD i 0)) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [weightRows_getElem]
    simp

end Zimin.F42.LabelGraph
