import Zimin.F42.LabelDictionary.Dictionary

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.Leading
open Words
open LabelDictionary (labelOf)

abbrev Canonical (n : ℕ) : Prop := n < 423 ∨ 1751 ≤ n ∧ n < 3079
def rankBit (n : ℕ) : Bool := if Canonical n then false else true

/-- One lookup of the head of the tail per label, in the label order. -/
def bitsMatch : List Word → ℕ → Bool
  | [], _ => true
  | w :: ws, n => decide (w.tail.head? = some (rankBit n)) && bitsMatch ws (n + 1)

theorem bitsMatch_sound (ws : List Word) : ∀ (n i : ℕ), bitsMatch ws n = true → i < ws.length →
    (ws.getD i []).tail.head? = some (rankBit (n + i)) := by
  induction ws with
  | nil =>
    intro n i _ hi
    exact False.elim (Nat.not_lt_zero i hi)
  | cons w ws ih =>
    intro n i h hi
    have pair := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      rw [List.getD_cons_zero, Nat.add_zero]
      exact of_decide_eq_true pair.1
    | succ i =>
      have small : i < ws.length := by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi
      have eq : n + (i + 1) = (n + 1) + i := by omega
      rw [List.getD_cons_succ, eq]
      exact ih (n+1) i pair.2 small

theorem dictionary_bits : bitsMatch LabelDictionary.labels 0 = true := by decide +kernel

theorem label_second (i : Fin 3502) : (labelOf i).tail.head? = some (rankBit i.val) := by
  have h : i.val < LabelDictionary.labels.length := by
    rw [LabelDictionary.labels_length]
    exact i.isLt
  simpa only [Nat.zero_add] using bitsMatch_sound LabelDictionary.labels 0 i.val dictionary_bits h

theorem rank_zero (n : ℕ) : rankBit n = false ↔ Canonical n := by
  by_cases h : Canonical n <;> simp [rankBit, h]

private theorem prefix_head {s w : Word} {c : Bool} (hs : s <+: w) (hc : s.head? = some c) :
    w.head? = some c := by
  obtain ⟨rest, rfl⟩ := hs
  cases s with
  | nil => cases hc
  | cons x s => exact hc

/-- For every witness to Triple, removing the final extension letter still
leaves the entire tail of the source label as a prefix of the free parent. -/
theorem parent_bit (a : Fin 3502) {B : Word} (pre : (labelOf a).tail <+: B)
    (short : (labelOf a).tail.length < B.length) : B.dropLast.head? = some (rankBit a.val) := by
  have keep := List.prefix_of_prefix_length_le pre (List.dropLast_prefix B)
    (by rw [List.length_dropLast]; omega)
  exact prefix_head keep (label_second a)

theorem parent_zero_iff (a : Fin 3502) {u : Word} {c : Bool} (pre : (labelOf a).tail <+: u ++ [c])
    (short : (labelOf a).tail.length < (u ++ [c]).length) : u.head? = some false ↔ Canonical a.val := by
  have hh := parent_bit a pre short
  rw [List.dropLast_concat] at hh
  constructor
  · intro h
    exact (rank_zero _).mp (Option.some.inj (hh.symm.trans h))
  · intro h
    exact hh.trans (congrArg some ((rank_zero _).mpr h))

private theorem flip_second {w : Word} {b : Bool} (h : w.tail.head? = some b) :
    (w.map Bool.not).tail.head? = some (!b) := by
  cases w with
  | nil => cases h
  | cons x ws =>
    cases ws with
    | nil => cases h
    | cons y ys =>
      have hy : y = b := Option.some.inj h
      subst b
      rfl

/-- Instantiated with Reflect.rank_word, this changes the source-rank class. -/
theorem complementary_rank {a j : Fin 3502} (hj : labelOf j = (labelOf a).map Bool.not) :
    Canonical j.val ↔ ¬Canonical a.val := by
  have hf := flip_second (label_second a)
  rw [← hj] at hf
  have eq := Option.some.inj ((label_second j).symm.trans hf)
  by_cases ha : Canonical a.val <;> by_cases hb : Canonical j.val <;> simp [rankBit, ha, hb] at eq ⊢

theorem rank422 : (labelOf 422).tail.head? = some false := label_second 422
theorem rank423 : (labelOf 423).tail.head? = some true := label_second 423
theorem endpoint_control : (labelOf 423).tail.head? = some true :=
  rank423
end Zimin.F42.LabelTables.TripleCover.Leading
