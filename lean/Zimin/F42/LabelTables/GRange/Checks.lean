import Zimin.F42.LabelTables.Defs
import Zimin.F42.Z3Full.Rows303

namespace Zimin.F42.LabelTables.GRange
open Words Z3Full

/-- Only the upper-bound component of a boundary row is needed for g. -/
def annotationOK (t : RTrie) (length : ℕ) (z : Word) : Bool :=
  match RTrie.find t z with
  | none => false
  | some a => decide (length - z.length + 1 ≤ a.2.1)

def gRow (t : RTrie) (p : Word × Word) : Bool := annotationOK t p.1.length p.2

def branchOK {q : ℕ} (t : RTrie) (length : ℕ) : Branch q → Bool
  | .cut _ z => annotationOK t (length + 1) z
  | .missing => true
  | .live _ => true

def pairOK {q : ℕ} (t : RTrie) (length : ℕ) (d : Branch q × Branch q) : Bool :=
  branchOK t length d.1 && branchOK t length d.2

abbrev AccurateLengths := ∀ k, k < 77381 → (wordAt3 k).length = lenOf3 k

/-- Recover the semantic boundary-pair statement from a test on the inexpensive length
and the two descriptors. Each emitted pair belongs to one cut and has one extra letter. -/
theorem checked_piece {q : ℕ} {w : ℕ → Word} {lengthOf : ℕ → ℕ} {t : RTrie}
    {d : ℕ → Branch q × Branch q} {s n : ℕ}
    (sizes : ∀ k, s ≤ k → k < s + n → (w k).length = lengthOf k)
    (h : (List.range' s n).all (fun k => pairOK t (lengthOf k) (d k)) = true) :
    (LabelDictionary.entriesOf w d s n).all (gRow t) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨L, z⟩ hp
  obtain ⟨k, c, lo, hi, hslot⟩ := LabelDictionary.mem_entriesOf.mp hp
  obtain ⟨⟨wit, he⟩, hL⟩ := LabelDictionary.branchCut_mem hslot
  have both := List.all_eq_true.mp h k (List.mem_range'_1.mpr ⟨lo, hi⟩)
  change (branchOK t (lengthOf k) (d k).1 && branchOK t (lengthOf k) (d k).2) = true at both
  have hb : branchOK t (lengthOf k) (LabelDictionary.sel c (d k)) = true := by
    cases c with
    | false => exact (Bool.and_eq_true_iff.mp both).1
    | true => exact (Bool.and_eq_true_iff.mp both).2
  rw [he] at hb
  change annotationOK t (lengthOf k + 1) z = true at hb
  change annotationOK t L.length z = true
  rw [hL, List.length_append, sizes k lo hi]
  exact hb

theorem fixed_piece {q : ℕ} {t : RTrie} {d : ℕ → Branch q × Branch q} {s n : ℕ}
    (sizes : AccurateLengths) (bound : s + n ≤ 77381)
    (h : (List.range' s n).all (fun k => pairOK t (lenOf3 k) (d k)) = true) :
    (LabelDictionary.entriesOf wordAt3 d s n).all (gRow t) = true :=
  checked_piece (fun k _ hk => sizes k (Nat.lt_of_lt_of_le hk bound)) h

theorem g_adv_le {t : RTrie} {T : LabelDictionary.Trie} {gs ls : List ℕ} {E : List (Word × Word)}
    (ha : annChk t T.words gs ls 0 = true)
    (hE : ∀ L z, (L, z) ∈ E ↔ Boundary3 L ∧ ShortestSuffix3 L z)
    (hd : E.all (gRow t) = true) {n : ℕ} (hn : n < T.words.length) {x : ℕ}
    (hx : Adv (T.words.getD n []) x) : x ≤ gs.getD n 0 := by
  obtain ⟨B, hB, hS, rfl⟩ := hx
  have hrow := List.all_eq_true.mp hd _ ((hE B _).mpr ⟨hB, hS⟩)
  have hf := annChk_find T.words gs ls 0 ha n hn
  rw [Nat.zero_add] at hf
  change annotationOK t B.length (T.words.getD n []) = true at hrow
  simpa only [annotationOK, hf, decide_eq_true_eq] using hrow

end Zimin.F42.LabelTables.GRange
