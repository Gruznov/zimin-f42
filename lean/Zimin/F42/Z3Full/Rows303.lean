import Zimin.F42.Z3Full.Table303
import Zimin.F42.Z3Upto12.Rows12
import Zimin.F42.Z3Full.BrF303Page0
import Zimin.F42.Z3Full.BrF303Page1
import Zimin.F42.Z3Full.BrF303Page2
import Zimin.F42.Z3Full.BrF303Page3
import Zimin.F42.Z3Full.BrF303Page4

/-!
# Z3Full — the branch table and the derived tests on the full table (definitions only)

* `brSet k` — the branch descriptors of the five parent sets (10263 … 10390, 37411 … 37474,
  68187 … 68218, 77109 … 77140, 77333 … 77380), `(.missing, .missing)` outside them.
* `br3 i` — for `i < 2559` **`brQ i`** (`Z3Upto12`), above `brSet`.
* `rowsB3 i` — the row `rows303 i` with its word and parent unchanged and the two branches of `br3 i`.
* `brOkK K i` — both branches of `rowsB3 i` pass `ShortCircuit.branch` (proved equal to `checkBranch` of
  `Certificate.lean`) and every live child is below `K` (`liveLt`); `brOkKN` — the same on natural numbers. With `K = 0`
  no live child is allowed: both extensions must be cuts.
* `wordAt3 k` — the word of ID `k` read through `rows303`.
* `lenOf3 k` — the length class: `lenOf` below 4219, the catalogue boundaries of the lengths 13 … 28 above (4219, 6703,
  10263, 15115, 21353, 28897, 37411, 46291, 54811, 62275, 68187, 72391, 75037, 76469, 77109, 77333, 77381).
* `ordOk3 k` — the length of `wordAt3 k` is `lenOf3 k` and, below 77380, the shortlex key `code`
  strictly increases from `k` to `k + 1`.

This module contains no theorem.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12

/-- Branch descriptors `(zero, one)` of the five parent sets. -/
def brSet (k : ℕ) : Branch 77381 × Branch 77381 :=
  if h0 : 10263 ≤ k ∧ k < 10391 then BrF303Page0.page.get ⟨k - 10263, by omega⟩
  else if h1 : 37411 ≤ k ∧ k < 37475 then BrF303Page1.page.get ⟨k - 37411, by omega⟩
  else if h2 : 68187 ≤ k ∧ k < 68219 then BrF303Page2.page.get ⟨k - 68187, by omega⟩
  else if h3 : 77109 ≤ k ∧ k < 77141 then BrF303Page3.page.get ⟨k - 77109, by omega⟩
  else if h4 : 77333 ≤ k ∧ k < 77381 then BrF303Page4.page.get ⟨k - 77333, by omega⟩
  else (.missing, .missing)

/-- Branch descriptors: `brQ` below 2559, these sets above. -/
def br3 (i : Fin 77381) : Branch 77381 × Branch 77381 :=
  if i.val < 2559 then brQ i else brSet i.val

def rowsB3 (i : Fin 77381) : Row 77381 := ⟨(rows303 i).word, (rows303 i).parent, (br3 i).1, (br3 i).2⟩

def brOkK (K : ℕ) (i : Fin 77381) : Bool :=
  SuffixTest.ShortCircuit.branch rowsB3 (rowsB3 i).word false (rowsB3 i).zero &&
    SuffixTest.ShortCircuit.branch rowsB3 (rowsB3 i).word true (rowsB3 i).one &&
    liveLt K (rowsB3 i).zero && liveLt K (rowsB3 i).one

def brOkKN (K k : ℕ) : Bool := if h : k < 77381 then brOkK K ⟨k, h⟩ else false

def wordAt3 (k : ℕ) : Word := if h : k < 77381 then (rows303 ⟨k, h⟩).word else []

/-- Length class: `lenOf` below 4219, the lengths 13 … 28 above (balanced on the boundaries). -/
def lenOf3 (k : ℕ) : ℕ :=
  if k < 4219 then lenOf k
  else
    if k < 54811 then
      if k < 21353 then
        if k < 10263 then
          if k < 6703 then
            13
          else
            14
        else
          if k < 15115 then
            15
          else
            16
      else
        if k < 37411 then
          if k < 28897 then
            17
          else
            18
        else
          if k < 46291 then
            19
          else
            20
    else
      if k < 75037 then
        if k < 68187 then
          if k < 62275 then
            21
          else
            22
        else
          if k < 72391 then
            23
          else
            24
      else
        if k < 77109 then
          if k < 76469 then
            25
          else
            26
        else
          if k < 77333 then
            27
          else
            28

def ordOk3 (k : ℕ) : Bool :=
  decide ((wordAt3 k).length = lenOf3 k) &&
    (decide (77381 ≤ k + 1) || decide (code (wordAt3 k) < code (wordAt3 (k + 1))))
end Zimin.F42.Z3Full
