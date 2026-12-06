import Zimin.F42.Z3Upto12.Complete12

/-!
# Z3Upto12 — the enumeration: no repetitions, exact counts by length, unique IDs

* `words12_nodup` — the shortlex key `code` strictly increases along the IDs 0 … 4218 (`code_step12`),
  so `words12` has no repetitions (`nodup_of_key`).
* `class0 … class12` — the length classes of `lenOf`: `lenOf k = l ↔ start ≤ k ∧ k < next`. The
  classes 0 … 11 hold for every `k`; the class 12 only below 4219, because `lenOf` is 12 for every
  `k ≥ 2559`.
* `lenOf_counts12` — the length classes of the IDs 0 … 4218 have the sizes `counts12` (`count_of_iff`).
* `words12_counts` — for every `l ≤ 12` exactly `counts12.getD l 0` words of `words12` have length `l`.
* `complete12_ids` — every free word of length ≤ 12 is the word of exactly one ID below 4219.

With `Complete12.complete12` this is the statement: there are exactly 1, 2, 4, 8, 16, 32, 64, 120, 218, 384,
650, 1060, 1660 binary words of length 0 … 12 without an instance of Z₃.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Count12
open Words Z3Core Z3Table Z3Prefix Z3Upto11

theorem words12_nodup : words12.Nodup :=
  nodup_of_key wordAtQ code 4219 Complete12.code_step12

theorem class0 (k : ℕ) : lenOf k = 0 ↔ 0 ≤ k ∧ k < 1 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class1 (k : ℕ) : lenOf k = 1 ↔ 1 ≤ k ∧ k < 3 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class2 (k : ℕ) : lenOf k = 2 ↔ 3 ≤ k ∧ k < 7 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class3 (k : ℕ) : lenOf k = 3 ↔ 7 ≤ k ∧ k < 15 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class4 (k : ℕ) : lenOf k = 4 ↔ 15 ≤ k ∧ k < 31 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class5 (k : ℕ) : lenOf k = 5 ↔ 31 ≤ k ∧ k < 63 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class6 (k : ℕ) : lenOf k = 6 ↔ 63 ≤ k ∧ k < 127 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class7 (k : ℕ) : lenOf k = 7 ↔ 127 ≤ k ∧ k < 247 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class8 (k : ℕ) : lenOf k = 8 ↔ 247 ≤ k ∧ k < 465 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class9 (k : ℕ) : lenOf k = 9 ↔ 465 ≤ k ∧ k < 849 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class10 (k : ℕ) : lenOf k = 10 ↔ 849 ≤ k ∧ k < 1499 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class11 (k : ℕ) : lenOf k = 11 ↔ 1499 ≤ k ∧ k < 2559 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem class12 (k : ℕ) (hk : k < 4219) : lenOf k = 12 ↔ 2559 ≤ k ∧ k < 4219 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem lenOf_counts12 : ∀ l : ℕ, l ≤ 12 →
    ((List.range 4219).filter (fun k => decide (lenOf k = l))).length = counts12.getD l 0
  | 0, _ => (count_of_iff lenOf 0 0 1 4219 (by omega) (by omega)
      (fun k _ => class0 k)).trans (by decide)
  | 1, _ => (count_of_iff lenOf 1 1 3 4219 (by omega) (by omega)
      (fun k _ => class1 k)).trans (by decide)
  | 2, _ => (count_of_iff lenOf 2 3 7 4219 (by omega) (by omega)
      (fun k _ => class2 k)).trans (by decide)
  | 3, _ => (count_of_iff lenOf 3 7 15 4219 (by omega) (by omega)
      (fun k _ => class3 k)).trans (by decide)
  | 4, _ => (count_of_iff lenOf 4 15 31 4219 (by omega) (by omega)
      (fun k _ => class4 k)).trans (by decide)
  | 5, _ => (count_of_iff lenOf 5 31 63 4219 (by omega) (by omega)
      (fun k _ => class5 k)).trans (by decide)
  | 6, _ => (count_of_iff lenOf 6 63 127 4219 (by omega) (by omega)
      (fun k _ => class6 k)).trans (by decide)
  | 7, _ => (count_of_iff lenOf 7 127 247 4219 (by omega) (by omega)
      (fun k _ => class7 k)).trans (by decide)
  | 8, _ => (count_of_iff lenOf 8 247 465 4219 (by omega) (by omega)
      (fun k _ => class8 k)).trans (by decide)
  | 9, _ => (count_of_iff lenOf 9 465 849 4219 (by omega) (by omega)
      (fun k _ => class9 k)).trans (by decide)
  | 10, _ => (count_of_iff lenOf 10 849 1499 4219 (by omega) (by omega)
      (fun k _ => class10 k)).trans (by decide)
  | 11, _ => (count_of_iff lenOf 11 1499 2559 4219 (by omega) (by omega)
      (fun k _ => class11 k)).trans (by decide)
  | 12, _ => (count_of_iff lenOf 12 2559 4219 4219 (by omega) (by omega)
      (fun k hk => class12 k hk)).trans (by decide)
  | l + 13, h => absurd h (by omega)

theorem words12_counts : ∀ l : ℕ, l ≤ 12 →
    (words12.filter (fun w => w.length = l)).length = counts12.getD l 0 := by
  intro l hl
  rw [← lenOf_counts12 l hl]
  unfold words12
  rw [List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr (fun k hk => by
    show decide ((wordAtQ k).length = l) = decide (lenOf k = l)
    rw [Complete12.len_eq12 k (List.mem_range.mp hk)]))

theorem complete12_ids : ∀ w : Word, w.length ≤ 12 → Words.Free 3 w →
    ∃! k : ℕ, k < 4219 ∧ wordAtQ k = w := by
  intro w hw hf
  obtain ⟨k, hk, hkw⟩ := List.mem_map.mp ((Complete12.complete12 w hw).mp hf)
  have hk' : k < 4219 := List.mem_range.mp hk
  refine ⟨k, ⟨hk', hkw⟩, ?_⟩
  intro k' hk2
  obtain ⟨hk2', hkw'⟩ := hk2
  rcases Nat.lt_trichotomy k' k with h | h | h
  · have hc := key_mono wordAtQ code 4219 Complete12.code_step12 k' k h hk'
    rw [hkw, hkw'] at hc
    exact absurd hc (Nat.lt_irrefl _)
  · exact h
  · have hc := key_mono wordAtQ code 4219 Complete12.code_step12 k k' h hk2'
    rw [hkw, hkw'] at hc
    exact absurd hc (Nat.lt_irrefl _)
end Zimin.F42.Z3Upto12.Count12
