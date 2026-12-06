import Zimin.F42.Checker
import Mathlib.Data.List.FinRange

namespace Zimin.F42
open Words

/-- Fin references enforce bounds; `missing` is never a complete branch. -/
inductive Branch (n : ℕ) where
  | live (child : Fin n)
  | cut (witness : Witness) (shortest : Word)
  | missing
  deriving Repr

structure Row (n : ℕ) where
  word : Word
  parent : Option (Fin n × Bool)
  zero : Branch n
  one : Branch n
  deriving Repr

def rowWords {n : ℕ} (rows : Fin n → Row n) : List Word :=
  List.ofFn (fun i => (rows i).word)

def checkParent {n : ℕ} (rows : Fin n → Row n) (i : Fin n) : Bool :=
  match (rows i).parent with
  | none => decide (i.val = 0 ∧ (rows i).word = [])
  | some (p, b) => decide (p.val < i.val ∧ (rows i).word = (rows p).word ++ [b]) &&
      !checkSuffix (rows i).word

def checkBranch {n : ℕ} (rows : Fin n → Row n) (u : Word) (b : Bool) : Branch n → Bool
  | .live j => decide ((rows j).word = u ++ [b])
  | .cut h z => checkWitness (u ++ [b]) h && checkShortest (u ++ [b]) z
  | .missing => false

def checkRow {n : ℕ} (rows : Fin n → Row n) (i : Fin n) : Bool :=
  checkParent rows i && checkBranch rows (rows i).word false (rows i).zero &&
    checkBranch rows (rows i).word true (rows i).one

/-- The check of the rows of a list of IDs against one table `rows`; two such checks join (`checkRows_append`). -/
def checkRows {n : ℕ} (rows : Fin n → Row n) (ids : List (Fin n)) : Bool :=
  ids.all (checkRow rows)

theorem checkRows_append {n : ℕ} (rows : Fin n → Row n) (a b : List (Fin n)) :
    checkRows rows (a ++ b) = true ↔ checkRows rows a = true ∧ checkRows rows b = true := by
  simp [checkRows]

theorem parent_spec {n : ℕ} {rows : Fin n → Row n} {i : Fin n}
    (h : checkParent rows i = true) :
    (rows i).word = [] ∨ ∃ p b, p.val < i.val ∧
      (rows i).word = (rows p).word ++ [b] ∧ checkSuffix (rows i).word = false := by
  cases he : (rows i).parent with
  | none =>
    have hh : i.val = 0 ∧ (rows i).word = [] := by simpa [checkParent, he] using h
    exact Or.inl hh.2
  | some p =>
    have hh : (p.1.val < i.val ∧ (rows i).word = (rows p.1).word ++ [p.2]) ∧
        checkSuffix (rows i).word = false := by simpa [checkParent, he] using h
    exact Or.inr ⟨p.1, p.2, hh.1.1, hh.1.2, hh.2⟩

theorem parents_sound {n : ℕ} {rows : Fin n → Row n}
    (h : ∀ i, checkParent rows i = true) : ∀ i, Free 3 (rows i).word := by
  have all : ∀ k, ∀ i : Fin n, i.val = k → Free 3 (rows i).word := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik
      rcases parent_spec (h i) with he | ⟨p, b, hp, he, hc⟩
      · rw [he]; exact free_nil
      · have hu := ih p.val (by omega) p rfl
        rw [he] at hc ⊢
        exact (check_extension_iff hu b).mp hc
  exact fun i => all i.val i rfl

theorem branch_closed {n : ℕ} {rows : Fin n → Row n} {u : Word} {b : Bool}
    {branch : Branch n} (h : checkBranch rows u b branch = true) :
    u ++ [b] ∈ rowWords rows ∨ Contains 3 (u ++ [b]) := by
  cases branch with
  | live j =>
    have he : (rows j).word = u ++ [b] := of_decide_eq_true h
    exact Or.inl (List.mem_ofFn.mpr ⟨j, he⟩)
  | cut wit z =>
    have hh := Bool.and_eq_true_iff.mp h
    exact Or.inr (checkWitness_sound hh.1)
  | missing => simp [checkBranch] at h

theorem checked_exact {n : ℕ} (hn : 0 < n) (rows : Fin n → Row n)
    (ids : List (Fin n)) (cover : ∀ i, i ∈ ids) (h : checkRows rows ids = true) :
    ∀ w : Word, Free 3 w ↔ w ∈ rowWords rows := by
  have hr (i : Fin n) : checkRow rows i = true := (List.all_eq_true.mp h) i (cover i)
  have hp (i : Fin n) : checkParent rows i = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hr i)).1).1
  have root : (rows ⟨0, hn⟩).word = [] := by
    rcases parent_spec (hp ⟨0, hn⟩) with hh | ⟨p, b, hlt, _⟩
    · exact hh
    · change p.val < 0 at hlt; omega
  apply closure_exact (rowWords rows) (List.mem_ofFn.mpr ⟨⟨0, hn⟩, root⟩)
  · intro u hu b
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    cases b with
    | false => exact branch_closed (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hr i)).1).2
    | true => exact branch_closed (Bool.and_eq_true_iff.mp (hr i)).2
  · intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact parents_sound hp i

theorem checked_morphic_exact {n : ℕ} (hn : 0 < n) (rows : Fin n → Row n)
    (ids : List (Fin n)) (cover : ∀ i, i ∈ ids) (h : checkRows rows ids = true) (w : Word) :
    MorphicFree 3 w ↔ w ∈ rowWords rows := by
  rw [← free_iff_morphic, checked_exact hn rows ids cover h]

theorem cut_boundary_entry {n : ℕ} {rows : Fin n → Row n} {u : Word} {b : Bool}
    {wit : Witness} {z : Word} (hu : Free 3 u)
    (h : checkBranch rows u b (.cut wit z) = true) :
    Boundary3 (u ++ [b]) ∧ ShortestSuffix3 (u ++ [b]) z := by
  have hh := Bool.and_eq_true_iff.mp h
  exact ⟨⟨u, b, rfl, hu, checkWitness_sound hh.1⟩, (checkShortest_iff _ _).mp hh.2⟩

end Zimin.F42
