import Zimin.F42.LabelDictionary.Lemmas
import Zimin.F42.Z3Tree.SemFull

/-!
# Boundary and dictionary — the bridges to the descriptors

Imports `Lemmas` and `SemFull` (the table `rows303`, `brOkD`, `brOkKN`, `br3`, `Complete12`). No check
module: the Boolean facts `chunk_checked` enter only as hypotheses.

* `rw303`, `br3N`, `free_wordAt3` — the words of the rows, `br3` on natural numbers, freeness of every
  `wordAt3 k` from that of the rows (`FullTree.free_all` is supplied by the caller).
* `branch_sem`, `branchQ_sem` — what one passed `ShortCircuit.branch` says: a live child's word equals the extension,
  or the extension contains Z₃ and the stored `z` is its shortest instance suffix (`checkShortest_iff`).
* `brOkD_sem`; `brOkKN_sem` and `below_sem` (IDs below 2559 through `br_below12` and `Bridge303`).
* `psem_of_all`, `psem_of_brOkKN`, `psem_below` — the pair semantics of one check module from its
  `chunk_checked`, without any new recognition.
-/

set_option maxRecDepth 100000
namespace Zimin.F42.LabelDictionary
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full
  Z3Tree.SemFull

/-- The words of the rows of the full table. -/
def rw303 (j : Fin 77381) : Word := (rows303 j).word

/-- `br3` (`brQ` below 2559, the five parent sets of `Rows303` above) on natural numbers. -/
def br3N (k : ℕ) : Branch 77381 × Branch 77381 := if h : k < 77381 then br3 ⟨k, h⟩ else (.missing, .missing)

theorem free_wordAt3 (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) (k : ℕ) : Free 3 (wordAt3 k) := by
  by_cases hk : k < 77381
  · unfold wordAt3
    rw [dif_pos hk]
    exact hfree ⟨k, hk⟩
  · unfold wordAt3
    rw [dif_neg hk]
    exact free_nil

/-- One passed branch against the rows `rowsB3` (words of `rows303`). -/
theorem branch_sem (u : Word) (c : Bool) (e : Branch 77381)
    (hb : SuffixTest.ShortCircuit.branch rowsB3 u c e = true) : DescSem rw303 u c e := by
  cases e with
  | live j =>
    have hd : decide ((rowsB3 j).word = u ++ [c]) = true := hb
    exact (of_decide_eq_true hd : (rowsB3 j).word = u ++ [c])
  | cut h z =>
    have hc : (checkWitness (u ++ [c]) h && SuffixTest.ShortCircuit.shortest (u ++ [c]) z) = true := hb
    have hh := Bool.and_eq_true_iff.mp hc
    exact ⟨checkWitness_sound hh.1,
      (checkShortest_iff _ _).mp ((SuffixTest.ShortCircuit.shortest_eq _ _).symm.trans hh.2)⟩
  | missing => simp [SuffixTest.ShortCircuit.branch] at hb

/-- One passed branch against the rows `rowsBQ` of `Z3Upto12`, with its live child below 4219. -/
theorem branchQ_sem (u : Word) (c : Bool) (e : Branch 77381)
    (hb : SuffixTest.ShortCircuit.branch rowsBQ u c e = true) (hl : liveLt 4219 e = true) : DescSem rw303 u c e := by
  cases e with
  | live j =>
    have hd : decide ((rowsBQ j).word = u ++ [c]) = true := hb
    have hd2 : decide (j.val < 4219) = true := hl
    have hj : j.val < 4352 := by
      have := of_decide_eq_true hd2
      omega
    show (rows303 j).word = u ++ [c]
    rw [Bridge303.rows303_lt j hj]
    exact of_decide_eq_true hd
  | cut h z =>
    have hc : (checkWitness (u ++ [c]) h && SuffixTest.ShortCircuit.shortest (u ++ [c]) z) = true := hb
    have hh := Bool.and_eq_true_iff.mp hc
    exact ⟨checkWitness_sound hh.1,
      (checkShortest_iff _ _).mp ((SuffixTest.ShortCircuit.shortest_eq _ _).symm.trans hh.2)⟩
  | missing => simp [SuffixTest.ShortCircuit.branch] at hb

/-- The strong reading of a checked `brOkD` (B modules). -/
theorem brOkD_sem (d : ℕ → Branch 77381 × Branch 77381) (K k : ℕ) (h : brOkD d K k = true) (c : Bool) :
    DescSem rw303 (wordAt3 k) c (sel c (d k)) := by
  have hk : k < 77381 := by
    by_cases hk : k < 77381
    · exact hk
    · unfold brOkD at h
      rw [dif_neg hk] at h
      exact absurd h (by decide)
  unfold brOkD at h
  rw [dif_pos hk] at h
  simp only [Bool.and_eq_true] at h
  have hw : wordAt3 k = (rows303 ⟨k, hk⟩).word := by
    unfold wordAt3
    rw [dif_pos hk]
  rw [hw]
  cases c with
  | false => exact branch_sem _ false (d k).1 h.1.1.1
  | true => exact branch_sem _ true (d k).2 h.1.1.2

/-- The strong reading of a checked `brOkKN` (the ranges of `Rows303`). -/
theorem brOkKN_sem (K k : ℕ) (h : brOkKN K k = true) (c : Bool) :
    DescSem rw303 (wordAt3 k) c (sel c (br3N k)) := by
  have hk : k < 77381 := by
    by_cases hk : k < 77381
    · exact hk
    · unfold brOkKN at h
      rw [dif_neg hk] at h
      exact absurd h (by decide)
  unfold brOkKN at h
  rw [dif_pos hk] at h
  simp only [brOkK, Bool.and_eq_true] at h
  have hw : wordAt3 k = (rows303 ⟨k, hk⟩).word := by
    unfold wordAt3
    rw [dif_pos hk]
  have hb : br3N k = br3 ⟨k, hk⟩ := by
    unfold br3N
    rw [dif_pos hk]
  rw [hw, hb]
  cases c with
  | false => exact branch_sem _ false _ h.1.1.1
  | true => exact branch_sem _ true _ h.1.1.2

/-- For the IDs below 2559: `br_below12` read through `Bridge303` (`br3 = brQ`, `rows303 = rowsQ`). -/
theorem below_sem (k : ℕ) (hk : k < 2559) (c : Bool) : DescSem rw303 (wordAt3 k) c (sel c (br3N k)) := by
  have hk7 : k < 77381 := by omega
  have hbr := Z3Upto12.Complete12.br_below12 ⟨k, hk7⟩ hk
  simp only [brOkQ, Bool.and_eq_true] at hbr
  have hw : wordAt3 k = (rowsQ ⟨k, hk7⟩).word := by
    rw [Bridge303.wordAt3_lt k (by omega)]
    unfold wordAtQ
    rw [dif_pos hk7]
  have hb : br3N k = brQ ⟨k, hk7⟩ := by
    unfold br3N
    rw [dif_pos hk7]
    exact Bridge303.br3_lt ⟨k, hk7⟩ hk
  rw [hw, hb]
  cases c with
  | false => exact branchQ_sem _ false _ hbr.1.1.1 hbr.1.2
  | true => exact branchQ_sem _ true _ hbr.1.1.2 hbr.2

/-- The pairs of one B module, from its `chunk_checked`. -/
theorem psem_of_all (d : ℕ → Branch 77381 × Branch 77381) (K s n : ℕ)
    (h : (List.range' s n).all (brOkD d K) = true) (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) :
    PSem wordAt3 s (s + n) (entriesOf wordAt3 d s n) :=
  psem_piece wordAt3 rw303 d s n (free_wordAt3 hfree) hfree
    (fun k h1 h2 c => brOkD_sem d K k (igood_of_all (brOkD d K) s n h k h1 h2) c)

/-- The pairs of one check module of `Z3Full` (`brOkKN`, descriptors `br3`), from its `chunk_checked`. -/
theorem psem_of_brOkKN (K s n : ℕ) (h : (List.range' s n).all (brOkKN K) = true)
    (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) :
    PSem wordAt3 s (s + n) (entriesOf wordAt3 br3N s n) :=
  psem_piece wordAt3 rw303 br3N s n (free_wordAt3 hfree) hfree
    (fun k h1 h2 c => brOkKN_sem K k (igood_of_all (brOkKN K) s n h k h1 h2) c)

/-- The pairs of the IDs below 2559 (descriptors `br3 = brQ`), from `Z3Upto12`. -/
theorem psem_below (hfree : ∀ j : Fin 77381, Free 3 (rows303 j).word) :
    PSem wordAt3 0 (0 + 2559) (entriesOf wordAt3 br3N 0 2559) :=
  psem_piece wordAt3 rw303 br3N 0 2559 (free_wordAt3 hfree) hfree
    (fun k _ h2 c => below_sem k (by omega) c)
end Zimin.F42.LabelDictionary
