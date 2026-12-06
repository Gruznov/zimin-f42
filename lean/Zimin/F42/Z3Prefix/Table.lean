import Zimin.F42.Z3Table.Paged
import Zimin.F42.Z3Table.BPage000
import Zimin.F42.Z3Table.BPage001
import Zimin.F42.Z3Table.BPage002
import Zimin.F42.Z3Table.BPage003
import Zimin.F42.Z3Table.BPage004
import Zimin.F42.Z3Table.BPage005
import Zimin.F42.Z3Table.BPage006
import Zimin.F42.Z3Table.BPage007
import Zimin.F42.Z3Table.BPage008
import Zimin.F42.Z3Table.BPage009
import Zimin.F42.Z3Table.BPage010
import Zimin.F42.Z3Table.BPage011
import Zimin.F42.Z3Table.BPage012
import Zimin.F42.Z3Table.BPage013

/-!
# Z3Prefix — the partial table (definitions only)

* `pageAt p` — the page `BPage000.page`, …, `BPage013.page`, for p = 0 … 13.
* `getP i` — for an ID `i < 3584` the real record `(pageAt (i / 256)).get (i % 256)`;
  above 3584 the fixed `dummy` entry (empty word, no parent, no tail). Parent and tail IDs are the
  real IDs: nothing is renumbered. `node` rejects `dummy` at every ID ≠ 0,
  and the checkpoints never use IDs ≥ 3584.
* `rowsP`, `tailsP` — the table in the form of `node`/`nodeChecks`.
* `blockIds s k` — IDs `s … s + k - 1` in increasing order; `halfIds p h` (128 IDs from
  256·p + 128·h), `quarterIds p q` (64 IDs from 256·p + 64·q), `idsBelow K`.

This module contains no theorem: the lemmas about it (`getP_addr`, `mem_blockIds`) are in `Upto1024`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Prefix
open Words Z3Core Z3Table

/-- The 14 pages 000 … 013, by page number. -/
def pageAt (p : Fin 14) : Page 77381 256 :=
  match p.val with
  | 0 => BPage000.page
  | 1 => BPage001.page
  | 2 => BPage002.page
  | 3 => BPage003.page
  | 4 => BPage004.page
  | 5 => BPage005.page
  | 6 => BPage006.page
  | 7 => BPage007.page
  | 8 => BPage008.page
  | 9 => BPage009.page
  | 10 => BPage010.page
  | 11 => BPage011.page
  | 12 => BPage012.page
  | _ => BPage013.page

/-- The fixed entry above the prefix: empty word, no parent, no tail. -/
def dummy : Entry 77381 := ⟨⟨[], none, .missing, .missing⟩, none⟩

/-- Partial table: the real records of pages 0 … 13 at their IDs. -/
def getP (i : Fin 77381) : Entry 77381 :=
  if h : i.val < 3584 then (pageAt ⟨i.val / 256, by omega⟩).get ⟨i.val % 256, by omega⟩ else dummy

def rowsP (i : Fin 77381) : Row 77381 := (getP i).row
def tailsP (i : Fin 77381) : Option (Fin 77381) := (getP i).tail

/-- IDs `s, s + 1, …, s + k - 1` (those below 77381), increasing. -/
def blockIds : ℕ → ℕ → List (Fin 77381)
  | _, 0 => []
  | s, k + 1 => if h : s < 77381 then ⟨s, h⟩ :: blockIds (s + 1) k else blockIds (s + 1) k

/-- Half `h` of page `p`: 128 IDs from 256·p + 128·h. -/
def halfIds (p : Fin 14) (h : Fin 2) : List (Fin 77381) := blockIds (256 * p.val + 128 * h.val) 128
/-- Quarter `q` of page `p`: 64 IDs from 256·p + 64·q. -/
def quarterIds (p : Fin 14) (q : Fin 4) : List (Fin 77381) := blockIds (256 * p.val + 64 * q.val) 64
/-- IDs 0 … K - 1. -/
def idsBelow (K : ℕ) : List (Fin 77381) := blockIds 0 K
end Zimin.F42.Z3Prefix
