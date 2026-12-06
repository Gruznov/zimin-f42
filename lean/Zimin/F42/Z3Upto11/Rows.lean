import Zimin.F42.Z3Prefix.Table
import Zimin.F42.Z3Upto11.BrPage000
import Zimin.F42.Z3Upto11.BrPage001
import Zimin.F42.Z3Upto11.BrPage002
import Zimin.F42.Z3Upto11.BrPage003
import Zimin.F42.Z3Upto11.BrPage004
import Zimin.F42.Z3Upto11.BrPage005

/-!
# Z3Upto11 — the branch table and the derived tests (definitions only)

* `brAt p` — branch page `p` (0 … 5); `brP i` — the pair of branch descriptors of the ID
  `i < 1536`, `(.missing, .missing)` above. The pages store `.missing` for the IDs 1499 … 1535:
  only the IDs 0 … 1498 (all words of length ≤ 10) carry branches.
* `rowsB i` — the row `rowsP i` with its word and parent unchanged and the two branches
  taken from `brP i`. The pages store `.missing` branches, so no equality of full
  `Row`s with them is claimed: only word and parent are shared, by definition.
* `branchAt i b` — branch `b` of `rowsB i`; `liveLt K e` — a live branch points below `K`.
* `brOk i` — both branches of `rowsB i` pass `ShortCircuit.branch` (proved equal to `checkBranch` of
  `Certificate.lean`), and every live child is below 2559. `brOkN` — the same on natural numbers.
* `wordAt k` — the word of ID `k` read through the partial table `rowsP`; `words11` — the words of IDs 0 … 2558;
  `counts11` — the numbers of words by length 0 … 11 (not used further in this library).
* `code` — the shortlex key `2^|w| + value(w)`; `lenOf k` — the length class of ID `k` (boundaries
  1, 3, 7, …, 1499, 2559); `ordOk k` — the length of `wordAt k` is `lenOf k`, and below 2558 the key
  strictly increases from `k` to `k + 1`.

This module contains no theorem: the lemmas are in `Complete11`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11
open Words Z3Core Z3Table Z3Prefix

/-- The 6 branch pages, by page number. -/
def brAt (p : Fin 6) : BrPage :=
  match p.val with
  | 0 => BrPage000.page
  | 1 => BrPage001.page
  | 2 => BrPage002.page
  | 3 => BrPage003.page
  | 4 => BrPage004.page
  | _ => BrPage005.page

/-- Branch descriptors `(zero, one)` of an ID. -/
def brP (i : Fin 77381) : Branch 77381 × Branch 77381 :=
  if h : i.val < 1536 then (brAt ⟨i.val / 256, by omega⟩).get ⟨i.val % 256, by omega⟩
  else (.missing, .missing)

/-- The row with the branch descriptors of `brP`; word and parent are those of `rowsP`. -/
def rowsB (i : Fin 77381) : Row 77381 := ⟨(rowsP i).word, (rowsP i).parent, (brP i).1, (brP i).2⟩

def branchAt (i : Fin 77381) : Bool → Branch 77381
  | false => (rowsB i).zero
  | true => (rowsB i).one

def liveLt (K : ℕ) : Branch 77381 → Bool
  | .live j => decide (j.val < K)
  | _ => true

def brOk (i : Fin 77381) : Bool :=
  SuffixTest.ShortCircuit.branch rowsB (rowsB i).word false (rowsB i).zero &&
    SuffixTest.ShortCircuit.branch rowsB (rowsB i).word true (rowsB i).one &&
    liveLt 2559 (rowsB i).zero && liveLt 2559 (rowsB i).one

def brOkN (k : ℕ) : Bool := if h : k < 77381 then brOk ⟨k, h⟩ else false

def wordAt (k : ℕ) : Word := if h : k < 77381 then (rowsP ⟨k, h⟩).word else []

def words11 : List Word := (List.range 2559).map wordAt

def counts11 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 120, 218, 384, 650, 1060]

/-- Shortlex key: `2^|w| + value(w)`, most significant bit first. -/
def code (w : Word) : ℕ := w.foldl (fun c x => 2 * c + (if x then 1 else 0)) 1

/-- Length class of the ID `k`: the IDs of length `l` are `[start l, start (l + 1))`. -/
def lenOf (k : ℕ) : ℕ :=
  if k < 127 then
    if k < 7 then (if k < 1 then 0 else if k < 3 then 1 else 2)
    else if k < 31 then (if k < 15 then 3 else 4)
    else (if k < 63 then 5 else 6)
  else if k < 849 then (if k < 247 then 7 else if k < 465 then 8 else 9)
  else if k < 1499 then 10 else if k < 2559 then 11 else 12

def ordOk (k : ℕ) : Bool :=
  decide ((wordAt k).length = lenOf k) &&
    (decide (2559 ≤ k + 1) || decide (code (wordAt k) < code (wordAt (k + 1))))
end Zimin.F42.Z3Upto11
