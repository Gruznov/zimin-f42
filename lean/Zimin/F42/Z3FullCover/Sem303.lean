import Zimin.F42.Z3Full.Bridge303

/-!
# Z3FullCover — Sem303: the general lemmas of the full table and the length classes

* `good_of_checks303` — a `nodeChecks` of `blockIds s k` on the full table gives `node` on `[s, s + k)`;
* `ord_spec` — what `ordOk3 k` means: the length class and the strict shortlex key from `k` to `k + 1`;
* `branch_step3`, `branch_ok` — what `brOkKN K k` means: each one-letter extension of the word of `k` is the word
  of an ID below `K` or contains an instance of Z₃;
* `class16`, `class20`, `class24`, `class28` — the length classes of `lenOf3` (class 28 below 77381).
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Full.FullSem
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12

/-- A `nodeChecks` of `blockIds s k` on the full table gives `node` on the whole interval `[s, s + k)`. -/
theorem good_of_checks303 (s k : ℕ) (h : nodeChecks rows303 tails303 (blockIds s k) = true) :
    Good rows303 tails303 s (s + k) :=
  fun i h1 h2 => node_of_mem h (Z3Prefix.Upto1024.mem_blockIds k s i h1 h2)

theorem ord_spec (k : ℕ) (h : ordOk3 k = true) :
    (wordAt3 k).length = lenOf3 k ∧ (k + 1 < 77381 → code (wordAt3 k) < code (wordAt3 (k + 1))) := by
  simp only [ordOk3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1, fun hk => h.2.resolve_left (by omega)⟩

/-- One checked branch: the extension is the word of a live child below `K`, or contains Z₃. -/
theorem branch_step3 (K : ℕ) (i : Fin 77381) (b : Bool) (e : Branch 77381)
    (hb : SuffixTest.ShortCircuit.branch rowsB3 (rowsB3 i).word b e = true) (hl : liveLt K e = true) :
    (∃ j : Fin 77381, j.val < K ∧ (rows303 j).word = (rows303 i).word ++ [b]) ∨
      Words.Contains 3 ((rows303 i).word ++ [b]) := by
  cases e with
  | live j =>
    left
    have hd : decide ((rowsB3 j).word = (rowsB3 i).word ++ [b]) = true := hb
    have he : (rowsB3 j).word = (rowsB3 i).word ++ [b] := of_decide_eq_true hd
    have hd2 : decide (j.val < K) = true := hl
    exact ⟨j, of_decide_eq_true hd2, he⟩
  | cut h _z =>
    right
    have hc : (checkWitness ((rowsB3 i).word ++ [b]) h &&
        SuffixTest.ShortCircuit.shortest ((rowsB3 i).word ++ [b]) _z) = true := hb
    exact checkWitness_sound (Bool.and_eq_true_iff.mp hc).1
  | missing => simp [SuffixTest.ShortCircuit.branch] at hb

theorem branch_ok (K k : ℕ) (h : brOkKN K k = true) : ∀ b : Bool,
    (∃ j : Fin 77381, j.val < K ∧ (rows303 j).word = wordAt3 k ++ [b]) ∨ Words.Contains 3 (wordAt3 k ++ [b]) := by
  intro b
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
  rw [hw]
  cases b with
  | false => exact branch_step3 K ⟨k, hk⟩ false (rowsB3 ⟨k, hk⟩).zero h.1.1.1 h.1.2
  | true => exact branch_step3 K ⟨k, hk⟩ true (rowsB3 ⟨k, hk⟩).one h.1.1.2 h.2

theorem class16 (k : ℕ) : lenOf3 k = 16 ↔ 15115 ≤ k ∧ k < 21353 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega

theorem class20 (k : ℕ) : lenOf3 k = 20 ↔ 46291 ≤ k ∧ k < 54811 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega

theorem class24 (k : ℕ) : lenOf3 k = 24 ↔ 72391 ≤ k ∧ k < 75037 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega

theorem class28 (k : ℕ) (hk : k < 77381) : lenOf3 k = 28 ↔ 77333 ≤ k ∧ k < 77381 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
end Zimin.F42.Z3Full.FullSem
