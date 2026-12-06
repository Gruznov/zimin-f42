import Zimin.F42.Z3Upto11.Rows
import Zimin.F42.Z3Upto12.Table12
import Zimin.F42.Z3Upto12.Br12Page000
import Zimin.F42.Z3Upto12.Br12Page001
import Zimin.F42.Z3Upto12.Br12Page002
import Zimin.F42.Z3Upto12.Br12Page003
import Zimin.F42.Z3Upto12.Br12Page004

/-!
# Z3Upto12 — the branch table and the derived tests on the extended table (definitions only)

* `br12At p` — branch page `p` (0 … 4) of the IDs 1499 … 2558, addressed by `i − 1499`; `brQ i` — for `i < 1499`
  **`brP i`** (`Z3Upto11`), for `1499 ≤ i < 2559` the entry of the branch pages `br12At`, above `(.missing, .missing)`.
* `rowsBQ i` — the row `rowsQ i` with its word and parent unchanged and the two branches taken from `brQ i`.
  The pages store `.missing` branches, so no equality of full `Row`s with them is claimed.
* `branchAtQ i b` — branch `b` of `rowsBQ i`.
* `brOkQ i` — both branches of `rowsBQ i` pass `ShortCircuit.branch` (proved equal to `checkBranch` of
  `Certificate.lean`) and every live child is below 4219 (`liveLt`). `brOkQN` — the same on natural numbers.
* `wordAtQ k` — the word of ID `k` read through `rowsQ`; `words12` — the words of IDs 0 … 4218;
  `counts12` — the numbers of words by length 0 … 12 (proved in `Count12`).
* `ordOkQ k` — the length of `wordAtQ k` is the class `lenOf k`, and below 4218 the shortlex
  key `code` strictly increases from `k` to `k + 1`.

This module contains no theorem: the lemmas are in `Complete12` and `Count12`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12
open Words Z3Core Z3Table Z3Prefix Z3Upto11

/-- The 5 branch pages of the IDs 1499 … 2558, by page number. -/
def br12At (p : Fin 5) : BrPage :=
  match p.val with
  | 0 => Br12Page000.page
  | 1 => Br12Page001.page
  | 2 => Br12Page002.page
  | 3 => Br12Page003.page
  | _ => Br12Page004.page

/-- Branch descriptors `(zero, one)` of an ID: `brP` below 1499, the entries of the pages `br12At` for 1499 … 2558. -/
def brQ (i : Fin 77381) : Branch 77381 × Branch 77381 :=
  if i.val < 1499 then brP i
  else if h : i.val < 2559 then (br12At ⟨(i.val - 1499) / 256, by omega⟩).get ⟨(i.val - 1499) % 256, by omega⟩
  else (.missing, .missing)

/-- The row of the extended table with the branch descriptors of `brQ`; word and parent are those of `rowsQ`. -/
def rowsBQ (i : Fin 77381) : Row 77381 := ⟨(rowsQ i).word, (rowsQ i).parent, (brQ i).1, (brQ i).2⟩

def branchAtQ (i : Fin 77381) : Bool → Branch 77381
  | false => (rowsBQ i).zero
  | true => (rowsBQ i).one

def brOkQ (i : Fin 77381) : Bool :=
  SuffixTest.ShortCircuit.branch rowsBQ (rowsBQ i).word false (rowsBQ i).zero &&
    SuffixTest.ShortCircuit.branch rowsBQ (rowsBQ i).word true (rowsBQ i).one &&
    liveLt 4219 (rowsBQ i).zero && liveLt 4219 (rowsBQ i).one

def brOkQN (k : ℕ) : Bool := if h : k < 77381 then brOkQ ⟨k, h⟩ else false

def wordAtQ (k : ℕ) : Word := if h : k < 77381 then (rowsQ ⟨k, h⟩).word else []

def words12 : List Word := (List.range 4219).map wordAtQ

def counts12 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 120, 218, 384, 650, 1060, 1660]

def ordOkQ (k : ℕ) : Bool :=
  decide ((wordAtQ k).length = lenOf k) &&
    (decide (4219 ≤ k + 1) || decide (code (wordAtQ k) < code (wordAtQ (k + 1))))
end Zimin.F42.Z3Upto12
