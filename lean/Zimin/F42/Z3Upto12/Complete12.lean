import Zimin.F42.Z3Upto11.Complete11
import Zimin.F42.Z3Upto12.Bounded12
import Zimin.F42.Z3Upto12.Rows12
import Zimin.F42.Z3Upto12.Nodes12
import Zimin.F42.Z3Upto12.Checks.B0
import Zimin.F42.Z3Upto12.Checks.B1
import Zimin.F42.Z3Upto12.Checks.B2
import Zimin.F42.Z3Upto12.Checks.B3
import Zimin.F42.Z3Upto12.Checks.B4
import Zimin.F42.Z3Upto12.Checks.B5
import Zimin.F42.Z3Upto12.Checks.B6
import Zimin.F42.Z3Upto12.Checks.B7
import Zimin.F42.Z3Upto12.Checks.B8
import Zimin.F42.Z3Upto12.Checks.O0
import Zimin.F42.Z3Upto12.Checks.O1
import Zimin.F42.Z3Upto12.Checks.O2
import Zimin.F42.Z3Upto12.Checks.O3
import Zimin.F42.Z3Upto12.Checks.O4
import Zimin.F42.Z3Upto12.Checks.O5
import Zimin.F42.Z3Upto12.Checks.O6

/-!
# Z3Upto12 — completeness and exactness for all words of length ≤ 12

* `br_new` — the 9 branch check modules `B0 … B8` glued over `[1499, 2559)`: both branches by `ShortCircuit.branch`,
  live children below 4219. `br_old` — for the IDs below 1499 `Complete11.br_below`, transferred to the extended table
  by `branch_congr`: its live children are below 2559, where the words of the two tables agree (`getQ` = `getP` below
  3584). `br_below12` — both together.
* `ord_good12` — the 7 order/length modules glued over `[2558, 4219)`; `len_eq12` and `code_step12` take
  `Complete11.len_eq` / `code_step` below 2559 and the new modules above.
* `checkRows_below12` — `F42.checkRows` (the check of `Certificate.lean`) of `rowsBQ` over all IDs 0 … 2558, through
  `ShortCircuit.checkRows_of_check`; the parent part from `checkParent_of_node`, the node and freeness facts and
  `checkParent_congr`.
* `complete12` — for every word `w` of length ≤ 12: `Free 3 w ↔ w ∈ words12`, by `closure_complete_upto` and
  `Nodes12.free_below12`. `complete12_morphic` — the same for `MorphicFree 3`.
* `words12_sound`, `wordAtQ_addr` (the bridge to the real getters of the 17 pages), `cut_boundaries12` (every cut
  branch below 2559 is a boundary word with the stored shortest suffix, `cut_boundary_entry`),
  `words11_prefix` (the first 2559 words are `words11`).

Nothing here concerns words of length ≥ 13, branches of IDs ≥ 2559 or IDs ≥ 4219.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto12.Complete12
open Words Z3Core Z3Table Z3Prefix Z3Upto11

theorem br_good12 : IGood brOkQN 1499 2559 :=
    igood_trans (igood_of_all brOkQN 1499 128 Checks.B0.chunk_checked) <|
    igood_trans (igood_of_all brOkQN 1627 128 Checks.B1.chunk_checked) <|
    igood_trans (igood_of_all brOkQN 1755 128 Checks.B2.chunk_checked) <|
    igood_trans (igood_of_all brOkQN 1883 128 Checks.B3.chunk_checked) <|
    igood_trans (igood_of_all brOkQN 2011 128 Checks.B4.chunk_checked) <|
    igood_trans (igood_of_all brOkQN 2139 128 Checks.B5.chunk_checked) <|
    igood_trans (igood_of_all brOkQN 2267 128 Checks.B6.chunk_checked) <|
    igood_trans (igood_of_all brOkQN 2395 128 Checks.B7.chunk_checked) <|
    (igood_of_all brOkQN 2523 36 Checks.B8.chunk_checked)

theorem br_new : ∀ i : Fin 77381, 1499 ≤ i.val → i.val < 2559 → brOkQ i = true := by
  intro i h1 h2
  have h := br_good12 i.val h1 h2
  unfold brOkQN at h
  rw [dif_pos i.isLt] at h
  exact h

theorem liveLt_of (K : ℕ) (e : Branch 77381) (h : liveLt K e = true) :
    ∀ j : Fin 77381, e = .live j → j.val < K := by
  intro j he
  subst he
  have hd : decide (j.val < K) = true := h
  exact of_decide_eq_true hd

theorem liveLt_mono (K K' : ℕ) (hK : K ≤ K') (e : Branch 77381) (h : liveLt K e = true) :
    liveLt K' e = true := by
  cases e with
  | live j =>
    have hd : decide (j.val < K) = true := h
    have hj : j.val < K := of_decide_eq_true hd
    show decide (j.val < K') = true
    exact decide_eq_true (by omega)
  | cut _ _ => rfl
  | missing => rfl

theorem brQ_lt (i : Fin 77381) (h : i.val < 1499) : brQ i = brP i := by
  unfold brQ
  rw [if_pos h]

theorem rowsBQ_lt (i : Fin 77381) (h : i.val < 1499) : rowsBQ i = rowsB i := by
  unfold rowsBQ rowsB
  rw [Nodes12.rowsQ_lt i (by omega), brQ_lt i h]

theorem word_lt (j : Fin 77381) (h : j.val < 3584) : (rowsBQ j).word = (rowsB j).word := by
  show (rowsQ j).word = (rowsP j).word
  rw [Nodes12.rowsQ_lt j h]

theorem br_old : ∀ i : Fin 77381, i.val < 1499 → brOkQ i = true := by
  intro i hi
  have hb := Complete11.br_below i hi
  simp only [brOk, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨h0, h1⟩, l0⟩, l1⟩ := hb
  have hw : ∀ j : Fin 77381, j.val < 2559 → (rowsB j).word = (rowsBQ j).word :=
    fun j hj => (word_lt j (by omega)).symm
  have e0 := branch_congr 2559 (rowsB i).word false (rowsB i).zero hw (liveLt_of 2559 _ l0)
  have e1 := branch_congr 2559 (rowsB i).word true (rowsB i).one hw (liveLt_of 2559 _ l1)
  have hr := rowsBQ_lt i hi
  simp only [brOkQ, hr, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, liveLt_mono 2559 4219 (by omega) _ l0⟩, liveLt_mono 2559 4219 (by omega) _ l1⟩
  · rw [← e0]; exact h0
  · rw [← e1]; exact h1

theorem br_below12 : ∀ i : Fin 77381, i.val < 2559 → brOkQ i = true := by
  intro i hi
  by_cases h : i.val < 1499
  · exact br_old i h
  · exact br_new i (by omega) hi

theorem ord_good12 : IGood ordOkQ 2558 4219 :=
    igood_trans (igood_of_all ordOkQ 2558 256 Checks.O0.chunk_checked) <|
    igood_trans (igood_of_all ordOkQ 2814 256 Checks.O1.chunk_checked) <|
    igood_trans (igood_of_all ordOkQ 3070 256 Checks.O2.chunk_checked) <|
    igood_trans (igood_of_all ordOkQ 3326 256 Checks.O3.chunk_checked) <|
    igood_trans (igood_of_all ordOkQ 3582 256 Checks.O4.chunk_checked) <|
    igood_trans (igood_of_all ordOkQ 3838 256 Checks.O5.chunk_checked) <|
    (igood_of_all ordOkQ 4094 125 Checks.O6.chunk_checked)

theorem wordAtQ_lt (k : ℕ) (hk : k < 3584) : wordAtQ k = wordAt k := by
  unfold wordAtQ wordAt
  rw [dif_pos (by omega : k < 77381), dif_pos (by omega : k < 77381)]
  exact congrArg Row.word (Nodes12.rowsQ_lt ⟨k, by omega⟩ hk)

theorem len_eq12 (k : ℕ) (hk : k < 4219) : (wordAtQ k).length = lenOf k := by
  by_cases h : k < 2559
  · rw [wordAtQ_lt k (by omega)]
    exact Complete11.len_eq k h
  · have hh := ord_good12 k (by omega) hk
    simp only [ordOkQ, Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.1

theorem code_step12 (k : ℕ) (hk : k + 1 < 4219) : code (wordAtQ k) < code (wordAtQ (k + 1)) := by
  by_cases h : k + 1 < 2559
  · rw [wordAtQ_lt k (by omega), wordAtQ_lt (k + 1) (by omega)]
    exact Complete11.code_step k h
  · have hh := ord_good12 k (by omega) (by omega)
    simp only [ordOkQ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hh
    exact hh.2.resolve_left (by omega)

theorem lenOf_ge (k : ℕ) (h1 : k < 4219) (h2 : 2559 ≤ k) : lenOf k = 12 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem lenOf_le12 (k : ℕ) : lenOf k ≤ 12 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem wordAtQ_fin (j : Fin 77381) : wordAtQ j.val = (rowsBQ j).word := by
  unfold wordAtQ
  rw [dif_pos j.isLt]
  rfl

theorem wordAtQ_free (k : ℕ) (hk : k < 4219) : Words.Free 3 (wordAtQ k) := by
  unfold wordAtQ
  rw [dif_pos (by omega : k < 77381)]
  exact Nodes12.free_below12 ⟨k, by omega⟩ hk

/-- The parent test of `rowsBQ` is the parent test of `rowsQ`: both read only word and parent. -/
theorem checkParent_eq12 (i : Fin 77381) : checkParent rowsBQ i = checkParent rowsQ i := rfl

theorem checkParent_q (i : Fin 77381) (hi : i.val < 3584) : checkParent rowsQ i = checkParent rowsP i :=
  checkParent_congr i (fun j hj => Nodes12.rowsQ_lt j (by omega))

theorem checkRows_below12 : checkRows rowsBQ (idsBelow 2559) = true := by
  apply SuffixTest.ShortCircuit.checkRows_of_check
  unfold SuffixTest.ShortCircuit.check
  apply List.all_eq_true.mpr
  intro i hi
  have hlt : i.val < 2559 := by
    have hb := Complete11.blockIds_bound 2559 0 i hi
    omega
  have hp0 : checkParent rowsP i = true :=
    checkParent_of_node (Upto3584.nodes_below i (by omega)) (Upto3584.free_below i (by omega))
  have hp : checkParent rowsBQ i = true := by
    rw [checkParent_eq12, checkParent_q i (by omega)]
    exact hp0
  have hbr := br_below12 i hlt
  simp only [brOkQ, Bool.and_eq_true] at hbr
  simp only [SuffixTest.ShortCircuit.row, hp, hbr.1.1.1, hbr.1.1.2, Bool.and_true]

/-- One checked branch of an ID below 2559: the extension is a word of `words12` or contains Z₃. -/
theorem branch_step12 (i : Fin 77381) (b : Bool) (e : Branch 77381)
    (hb : SuffixTest.ShortCircuit.branch rowsBQ (rowsBQ i).word b e = true) (hl : liveLt 4219 e = true) :
    (rowsBQ i).word ++ [b] ∈ words12 ∨ Words.Contains 3 ((rowsBQ i).word ++ [b]) := by
  cases e with
  | live j =>
    left
    have hd : decide ((rowsBQ j).word = (rowsBQ i).word ++ [b]) = true := hb
    have he : (rowsBQ j).word = (rowsBQ i).word ++ [b] := of_decide_eq_true hd
    have hd2 : decide (j.val < 4219) = true := hl
    have hj : j.val < 4219 := of_decide_eq_true hd2
    refine List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, ?_⟩
    rw [← he]
    exact wordAtQ_fin j
  | cut h _z =>
    right
    have hc : (checkWitness ((rowsBQ i).word ++ [b]) h &&
        SuffixTest.ShortCircuit.shortest ((rowsBQ i).word ++ [b]) _z) = true := hb
    exact checkWitness_sound (Bool.and_eq_true_iff.mp hc).1
  | missing => simp [SuffixTest.ShortCircuit.branch] at hb

theorem root_mem12 : ([] : Word) ∈ words12 := by
  have h0 : wordAtQ 0 = [] := by decide
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), h0⟩

theorem closed12 : ∀ u ∈ words12, u.length < 12 → ∀ b : Bool,
    u ++ [b] ∈ words12 ∨ Words.Contains 3 (u ++ [b]) := by
  intro u hu hlen b
  obtain ⟨k, hk, hku⟩ := List.mem_map.mp hu
  have hk' : k < 4219 := List.mem_range.mp hk
  have hlt : k < 2559 := by
    rcases Nat.lt_or_ge k 2559 with h | h
    · exact h
    · have h2 := lenOf_ge k hk' h
      have h1 := len_eq12 k hk'
      rw [hku] at h1
      omega
  have hk77 : k < 77381 := by omega
  have hw : u = (rowsBQ ⟨k, hk77⟩).word := by
    rw [← hku]
    exact wordAtQ_fin ⟨k, hk77⟩
  have hbr := br_below12 ⟨k, hk77⟩ hlt
  simp only [brOkQ, Bool.and_eq_true] at hbr
  rw [hw]
  cases b with
  | false => exact branch_step12 ⟨k, hk77⟩ false (rowsBQ ⟨k, hk77⟩).zero hbr.1.1.1 hbr.1.2
  | true => exact branch_step12 ⟨k, hk77⟩ true (rowsBQ ⟨k, hk77⟩).one hbr.1.1.2 hbr.2

theorem words12_sound : ∀ w ∈ words12, w.length ≤ 12 ∧ Words.Free 3 w := by
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  have hk' : k < 4219 := List.mem_range.mp hk
  refine ⟨?_, wordAtQ_free k hk'⟩
  rw [len_eq12 k hk']
  exact lenOf_le12 k

theorem complete12 : ∀ w : Word, w.length ≤ 12 → (Words.Free 3 w ↔ w ∈ words12) := by
  intro w hw
  constructor
  · intro hf
    exact closure_complete_upto words12 12 root_mem12 closed12 w hw hf
  · intro hm
    exact (words12_sound w hm).2

theorem complete12_morphic : ∀ w : Word, w.length ≤ 12 → (Words.MorphicFree 3 w ↔ w ∈ words12) := by
  intro w hw
  rw [← free_iff_morphic]
  exact complete12 w hw

theorem wordAtQ_addr : ∀ (p : Fin 17) (o : Fin 256), 256 * p.val + o.val < 4219 →
    wordAtQ (256 * p.val + o.val) = ((pageAt17 p).get o).row.word := by
  intro p o _h
  unfold wordAtQ
  rw [dif_pos (Nodes12.addr17_lt p o)]
  exact congrArg (fun e => e.row.word) (Nodes12.getQ_addr p o)

theorem cut_boundaries12 : ∀ i : Fin 77381, i.val < 2559 → ∀ (b : Bool) (h : Witness) (z : Word),
    branchAtQ i b = .cut h z → Boundary3 ((rowsQ i).word ++ [b]) ∧ ShortestSuffix3 ((rowsQ i).word ++ [b]) z := by
  intro i hi b h z he
  have hbr := br_below12 i hi
  simp only [brOkQ, Bool.and_eq_true] at hbr
  have hf : Words.Free 3 (rowsBQ i).word := Nodes12.free_below12 i (by omega)
  have hb : SuffixTest.ShortCircuit.branch rowsBQ (rowsBQ i).word b (branchAtQ i b) = true := by
    cases b
    · exact hbr.1.1.1
    · exact hbr.1.1.2
  rw [he, SuffixTest.ShortCircuit.branch_eq] at hb
  exact cut_boundary_entry hf hb

theorem words11_prefix : words12.take 2559 = Z3Upto11.words11 := by
  unfold words12 Z3Upto11.words11
  rw [← List.map_take, List.take_range, Nat.min_eq_left (by decide : (2559 : ℕ) ≤ 4219)]
  exact List.map_congr_left (fun k hk => wordAtQ_lt k (by have := List.mem_range.mp hk; omega))
end Zimin.F42.Z3Upto12.Complete12
