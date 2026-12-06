import Zimin.F42.Z3FullCover.Sem303

/-!
# Full tree — SemFull: the shared definitions and lemmas of the full tree (lengths 13 … 28)

* `wordsFull`, `countsFull` — the 77381 words of the full table `rows303` and their numbers by length.
* `brOkD d K k` — both branches of the ID `k` with the descriptors `d k` pass `ShortCircuit.branch` (= `checkBranch`)
  against the words of `rows303`, read through `rowsB3` exactly as in `brOkK` (only its words are used, they are those
  of `rows303`), and every live child is below `K`; `false` for `k ≥ 77381`. It is `brOkK` with the branch pair `d k`
  instead of `br3`. The descriptors are data of the check modules: never trusted, every one used is checked.
* `BrSem K k` — what a checked branch means: each one-letter extension of the word of `k` is the word of an ID below `K`
  or contains an instance of Z₃ (the form of `branch_ok`); `ISem K a b` — on `[a, b)`.
* `branch_ok_data` — `brOkD d K k = true → BrSem K k` for every `d`, from `branch_step3`; no assumption on `d`.
* `isem_of_all`, `isem_of_brOkKN` — the semantic interval of a module with its own descriptors or of a checked `brOkKN`
  module.
* `len_of_ord`, `code_of_ord` — lengths and the strict shortlex key below `e` from `Z3Upto12` (below 4219)
  and an interval of `ordOk3` from 4218.
* `lenOf3_ge13`, `lenOf3_le28`, `cls0 … cls28` — the length classes of `lenOf3` below 77381.
* `wordAt3_fin`, `complete_upto_of` — the completeness up to a length from the cumulative facts up to one length, by
  `closure_complete_upto` and `Complete12.closed12`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.SemFull
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full

def wordsFull : List Word := (List.range 77381).map wordAt3

def countsFull : List ℕ := [1, 2, 4, 8, 16, 32, 64, 120, 218, 384, 650, 1060, 1660, 2484, 3560, 4852, 6238, 7544, 8514, 8880, 8520, 7464, 5912, 4204, 2646, 1432, 640, 224, 48]

def brOkD (d : ℕ → Branch 77381 × Branch 77381) (K k : ℕ) : Bool :=
  if h : k < 77381 then
    SuffixTest.ShortCircuit.branch rowsB3 (rowsB3 ⟨k, h⟩).word false (d k).1 &&
      SuffixTest.ShortCircuit.branch rowsB3 (rowsB3 ⟨k, h⟩).word true (d k).2 &&
      liveLt K (d k).1 && liveLt K (d k).2
  else false

def BrSem (K k : ℕ) : Prop := ∀ b : Bool,
  (∃ j : Fin 77381, j.val < K ∧ (rows303 j).word = wordAt3 k ++ [b]) ∨ Words.Contains 3 (wordAt3 k ++ [b])

def ISem (K a b : ℕ) : Prop := ∀ k, a ≤ k → k < b → BrSem K k

theorem branch_ok_data (d : ℕ → Branch 77381 × Branch 77381) (K k : ℕ) (h : brOkD d K k = true) : BrSem K k := by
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
  unfold BrSem
  intro b
  rw [hw]
  cases b with
  | false => exact FullSem.branch_step3 K ⟨k, hk⟩ false (d k).1 h.1.1.1 h.1.2
  | true => exact FullSem.branch_step3 K ⟨k, hk⟩ true (d k).2 h.1.1.2 h.2

theorem brsem_mono {K K' : ℕ} (hK : K ≤ K') {k : ℕ} (h : BrSem K k) : BrSem K' k := by
  unfold BrSem at h ⊢
  intro b
  rcases h b with ⟨j, hj, he⟩ | hc
  · exact Or.inl ⟨j, Nat.lt_of_lt_of_le hj hK, he⟩
  · exact Or.inr hc

theorem isem_trans {K a b c : ℕ} (h1 : ISem K a b) (h2 : ISem K b c) : ISem K a c := by
  intro k ha hc
  by_cases hb : k < b
  · exact h1 k ha hb
  · exact h2 k (by omega) hc

theorem isem_mono {K K' a b : ℕ} (hK : K ≤ K') (h : ISem K a b) : ISem K' a b :=
  fun k h1 h2 => brsem_mono hK (h k h1 h2)

theorem isem_of_all (d : ℕ → Branch 77381 × Branch 77381) (K s n : ℕ)
    (h : (List.range' s n).all (brOkD d K) = true) : ISem K s (s + n) :=
  fun k h1 h2 => branch_ok_data d K k (igood_of_all (brOkD d K) s n h k h1 h2)

/-- The semantic interval of a checked `brOkKN` module. -/
theorem isem_of_brOkKN (K s n : ℕ) (h : (List.range' s n).all (brOkKN K) = true) : ISem K s (s + n) :=
  fun k h1 h2 => FullSem.branch_ok K k (igood_of_all (brOkKN K) s n h k h1 h2)

theorem wordAt3_fin (j : Fin 77381) : wordAt3 j.val = (rows303 j).word := by
  unfold wordAt3
  exact dif_pos j.isLt

theorem len_of_ord {e : ℕ} (h : IGood ordOk3 4218 e) : ∀ k, k < e → (wordAt3 k).length = lenOf3 k := by
  intro k hk
  by_cases h4 : k < 4219
  · rw [Bridge303.wordAt3_lt k (by omega), Bridge303.lenOf3_lt k h4]
    exact Z3Upto12.Complete12.len_eq12 k h4
  · exact (FullSem.ord_spec k (h k (by omega) hk)).1

theorem code_of_ord {e : ℕ} (he : e ≤ 77381) (h : IGood ordOk3 4218 e) :
    ∀ k, k + 1 < e → code (wordAt3 k) < code (wordAt3 (k + 1)) := by
  intro k hk
  by_cases h4 : k + 1 < 4219
  · rw [Bridge303.wordAt3_lt k (by omega), Bridge303.wordAt3_lt (k + 1) (by omega)]
    exact Z3Upto12.Complete12.code_step12 k h4
  · exact (FullSem.ord_spec k (h k (by omega) (by omega))).2 (by omega)

theorem lenOf3_ge13 (k : ℕ) (hk : 4219 ≤ k) : 13 ≤ lenOf3 k := by
  unfold lenOf3
  repeat' split
  all_goals omega

theorem lenOf3_le28 (k : ℕ) : lenOf3 k ≤ 28 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega

theorem cls0 (k : ℕ) (hk : k < 77381) : lenOf3 k = 0 ↔ 0 ≤ k ∧ k < 1 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class0 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls1 (k : ℕ) (hk : k < 77381) : lenOf3 k = 1 ↔ 1 ≤ k ∧ k < 3 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class1 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls2 (k : ℕ) (hk : k < 77381) : lenOf3 k = 2 ↔ 3 ≤ k ∧ k < 7 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class2 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls3 (k : ℕ) (hk : k < 77381) : lenOf3 k = 3 ↔ 7 ≤ k ∧ k < 15 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class3 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls4 (k : ℕ) (hk : k < 77381) : lenOf3 k = 4 ↔ 15 ≤ k ∧ k < 31 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class4 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls5 (k : ℕ) (hk : k < 77381) : lenOf3 k = 5 ↔ 31 ≤ k ∧ k < 63 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class5 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls6 (k : ℕ) (hk : k < 77381) : lenOf3 k = 6 ↔ 63 ≤ k ∧ k < 127 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class6 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls7 (k : ℕ) (hk : k < 77381) : lenOf3 k = 7 ↔ 127 ≤ k ∧ k < 247 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class7 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls8 (k : ℕ) (hk : k < 77381) : lenOf3 k = 8 ↔ 247 ≤ k ∧ k < 465 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class8 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls9 (k : ℕ) (hk : k < 77381) : lenOf3 k = 9 ↔ 465 ≤ k ∧ k < 849 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class9 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls10 (k : ℕ) (hk : k < 77381) : lenOf3 k = 10 ↔ 849 ≤ k ∧ k < 1499 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class10 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls11 (k : ℕ) (hk : k < 77381) : lenOf3 k = 11 ↔ 1499 ≤ k ∧ k < 2559 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class11 k
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls12 (k : ℕ) (hk : k < 77381) : lenOf3 k = 12 ↔ 2559 ≤ k ∧ k < 4219 := by
  by_cases h : k < 4219
  · rw [Bridge303.lenOf3_lt k h]
    exact Z3Upto12.Count12.class12 k h
  · have h13 := lenOf3_ge13 k (by omega)
    omega
theorem cls13 (k : ℕ) (hk : k < 77381) : lenOf3 k = 13 ↔ 4219 ≤ k ∧ k < 6703 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls14 (k : ℕ) (hk : k < 77381) : lenOf3 k = 14 ↔ 6703 ≤ k ∧ k < 10263 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls15 (k : ℕ) (hk : k < 77381) : lenOf3 k = 15 ↔ 10263 ≤ k ∧ k < 15115 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls16 (k : ℕ) (hk : k < 77381) : lenOf3 k = 16 ↔ 15115 ≤ k ∧ k < 21353 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls17 (k : ℕ) (hk : k < 77381) : lenOf3 k = 17 ↔ 21353 ≤ k ∧ k < 28897 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls18 (k : ℕ) (hk : k < 77381) : lenOf3 k = 18 ↔ 28897 ≤ k ∧ k < 37411 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls19 (k : ℕ) (hk : k < 77381) : lenOf3 k = 19 ↔ 37411 ≤ k ∧ k < 46291 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls20 (k : ℕ) (hk : k < 77381) : lenOf3 k = 20 ↔ 46291 ≤ k ∧ k < 54811 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls21 (k : ℕ) (hk : k < 77381) : lenOf3 k = 21 ↔ 54811 ≤ k ∧ k < 62275 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls22 (k : ℕ) (hk : k < 77381) : lenOf3 k = 22 ↔ 62275 ≤ k ∧ k < 68187 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls23 (k : ℕ) (hk : k < 77381) : lenOf3 k = 23 ↔ 68187 ≤ k ∧ k < 72391 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls24 (k : ℕ) (hk : k < 77381) : lenOf3 k = 24 ↔ 72391 ≤ k ∧ k < 75037 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls25 (k : ℕ) (hk : k < 77381) : lenOf3 k = 25 ↔ 75037 ≤ k ∧ k < 76469 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls26 (k : ℕ) (hk : k < 77381) : lenOf3 k = 26 ↔ 76469 ≤ k ∧ k < 77109 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls27 (k : ℕ) (hk : k < 77381) : lenOf3 k = 27 ↔ 77109 ≤ k ∧ k < 77333 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega
theorem cls28 (k : ℕ) (hk : k < 77381) : lenOf3 k = 28 ↔ 77333 ≤ k ∧ k < 77381 := by
  have h12 := Z3Upto12.Complete12.lenOf_le12 k
  unfold lenOf3
  repeat' split
  all_goals omega

/-- Completeness up to the length `L` from the cumulative facts up to one length: the words of all IDs below `e` are
free, the words of the IDs in `[s, e)` have length at least `L`, and the branches of every ID in `[2559, s)` are checked
with live children below `e` (below 2559: `Complete12.closed12`). -/
theorem complete_upto_of (L s e : ℕ) (he4 : 4219 ≤ e) (he : e ≤ 77381) (hs : 2559 ≤ s)
    (hlen : ∀ k, s ≤ k → k < e → L ≤ (wordAt3 k).length)
    (hfree : ∀ i : Fin 77381, i.val < e → Words.Free 3 (rows303 i).word)
    (hbr : ISem e 2559 s) :
    ∀ w : Word, w.length ≤ L → (Words.Free 3 w ↔ w ∈ (List.range e).map wordAt3) := by
  have hmem : ∀ k, k < e → wordAt3 k ∈ (List.range e).map wordAt3 :=
    fun k hk => List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  have h12 : ∀ v, v ∈ words12 → v ∈ (List.range e).map wordAt3 := by
    intro v hv
    rw [← Bridge303.words12_eq] at hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    exact hmem k (by have := List.mem_range.mp hk; omega)
  have root : ([] : Word) ∈ (List.range e).map wordAt3 := h12 _ Z3Upto12.Complete12.root_mem12
  have closed : ∀ u ∈ (List.range e).map wordAt3, u.length < L → ∀ b : Bool,
      u ++ [b] ∈ (List.range e).map wordAt3 ∨ Words.Contains 3 (u ++ [b]) := by
    intro u hu hlu b
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu
    have hke : k < e := List.mem_range.mp hk
    have hks : k < s := by
      by_cases hc : k < s
      · exact hc
      · have := hlen k (by omega) hke
        omega
    by_cases h2559 : k < 2559
    · have hq : wordAt3 k = wordAtQ k := Bridge303.wordAt3_lt k (by omega)
      have hin : wordAtQ k ∈ words12 := List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
      have hl12 : (wordAtQ k).length < 12 := by
        rw [Z3Upto12.Complete12.len_eq12 k (by omega)]
        have h1 := Z3Upto12.Complete12.lenOf_le12 k
        have h2 : lenOf k ≠ 12 := fun hl => by
          have := (Z3Upto12.Count12.class12 k (by omega)).mp hl
          omega
        omega
      rw [hq]
      rcases Z3Upto12.Complete12.closed12 (wordAtQ k) hin hl12 b with h | h
      · exact Or.inl (h12 _ h)
      · exact Or.inr h
    · rcases hbr k (by omega) hks b with ⟨j, hj, hje⟩ | hc
      · left
        rw [← hje, ← wordAt3_fin j]
        exact hmem j.val hj
      · exact Or.inr hc
  intro w hwL
  constructor
  · intro hf
    exact closure_complete_upto ((List.range e).map wordAt3) L root closed w hwL hf
  · intro hm
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
    have hke : k < e := List.mem_range.mp hk
    have h := hfree ⟨k, by omega⟩ hke
    rw [← wordAt3_fin] at h
    exact h
end Zimin.F42.Z3Tree.SemFull
