import Zimin.F42.Z3Prefix.Table
import Zimin.F42.Z3Table.BPage014
import Zimin.F42.Z3Table.BPage015
import Zimin.F42.Z3Table.BPage016

/-!
# Z3Upto12 — the extended partial table (definitions only)

* `pageAtQ p` — the pages 014, 015, 016 (`BPage014`, `BPage015`, `BPage016`), for p = 0, 1, 2.
* `pageAt17 p` — the 17 pages 000 … 016: `pageAt` of `Z3Prefix` below 14, `pageAtQ` above.
* `getQ i` — for an ID `i < 3584` **`getP i`** (`Z3Prefix`), for `3584 ≤ i < 4352` the real record
  `(pageAtQ (i / 256 - 14)).get (i % 256)`, above the fixed `dummy`. So `getQ` extends `getP` by definition: parent and
  tail IDs are the real IDs, nothing is renumbered, and every fact about `getP` below 3584 holds for `getQ`
  (`Nodes12.getQ_lt`).
* `rowsQ`, `tailsQ` — the table in the form of `node`/`nodeChecks`.

This module contains no theorem: the lemmas about it are in `Nodes12`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12
open Words Z3Core Z3Table Z3Prefix

/-- The pages 014, 015, 016, by page number minus 14. -/
def pageAtQ (p : Fin 3) : Page 77381 256 :=
  match p.val with
  | 0 => BPage014.page
  | 1 => BPage015.page
  | _ => BPage016.page

/-- The 17 pages 000 … 016, by page number. -/
def pageAt17 (p : Fin 17) : Page 77381 256 :=
  if h : p.val < 14 then pageAt ⟨p.val, h⟩ else pageAtQ ⟨p.val - 14, by have := p.isLt; omega⟩

/-- Extended partial table: `getP` below 3584, the real records of pages 14–16 above. -/
def getQ (i : Fin 77381) : Entry 77381 :=
  if i.val < 3584 then getP i
  else if h : i.val < 4352 then (pageAtQ ⟨i.val / 256 - 14, by omega⟩).get ⟨i.val % 256, by omega⟩ else dummy

def rowsQ (i : Fin 77381) : Row 77381 := (getQ i).row
def tailsQ (i : Fin 77381) : Option (Fin 77381) := (getQ i).tail
end Zimin.F42.Z3Upto12
