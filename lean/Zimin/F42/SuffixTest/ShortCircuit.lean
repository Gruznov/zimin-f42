import Zimin.F42.Certificate

namespace Zimin.F42.SuffixTest.ShortCircuit
open Words

/-- The length disjunct is cheap and avoids irrelevant recognitions of longer suffixes. -/
def shortest (L z : Word) : Bool :=
  decide (z <:+ L) && checkInstance 3 z &&
    L.tails.all (fun y => decide (z.length ≤ y.length) || !checkInstance 3 y)

theorem shortest_eq (L z : Word) : shortest L z = checkShortest L z := by
  simp only [shortest, checkShortest, Bool.or_comm]

def branch {n : ℕ} (rows : Fin n → Row n) (u : Word) (b : Bool) : Branch n → Bool
  | .live j => decide ((rows j).word = u ++ [b])
  | .cut h z => checkWitness (u ++ [b]) h && shortest (u ++ [b]) z
  | .missing => false

theorem branch_eq {n : ℕ} (rows : Fin n → Row n) (u : Word) (b : Bool) (e : Branch n) :
    branch rows u b e = checkBranch rows u b e := by
  cases e <;> simp only [branch, checkBranch, shortest_eq]

def row {n : ℕ} (rows : Fin n → Row n) (i : Fin n) : Bool :=
  checkParent rows i && branch rows (rows i).word false (rows i).zero &&
    branch rows (rows i).word true (rows i).one

theorem row_eq {n : ℕ} (rows : Fin n → Row n) (i : Fin n) : row rows i = checkRow rows i := by
  simp only [row, checkRow, branch_eq]

def check {n : ℕ} (rows : Fin n → Row n) (ids : List (Fin n)) : Bool := ids.all (row rows)

theorem check_eq {n : ℕ} (rows : Fin n → Row n) (ids : List (Fin n)) :
    check rows ids = checkRows rows ids := by
  unfold check checkRows
  congr 1
  funext i
  exact row_eq rows i

theorem check_append {n : ℕ} (rows : Fin n → Row n) (a b : List (Fin n)) :
    check rows (a ++ b) = true ↔ check rows a = true ∧ check rows b = true := by
  simp only [check_eq, checkRows_append]

theorem checkRows_of_check {n : ℕ} (rows : Fin n → Row n) (ids : List (Fin n))
    (h : check rows ids = true) : checkRows rows ids = true := by
  rwa [check_eq] at h

end Zimin.F42.SuffixTest.ShortCircuit
