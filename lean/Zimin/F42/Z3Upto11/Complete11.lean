import Zimin.F42.Z3Prefix.Upto3584
import Zimin.F42.Z3Upto11.Bounded
import Zimin.F42.Z3Upto11.Rows
import Zimin.F42.Z3Upto11.Checks.Br00
import Zimin.F42.Z3Upto11.Checks.Br01
import Zimin.F42.Z3Upto11.Checks.Br02
import Zimin.F42.Z3Upto11.Checks.Br03
import Zimin.F42.Z3Upto11.Checks.Br04
import Zimin.F42.Z3Upto11.Checks.Br05
import Zimin.F42.Z3Upto11.Checks.Br06
import Zimin.F42.Z3Upto11.Checks.Br07
import Zimin.F42.Z3Upto11.Checks.Br08
import Zimin.F42.Z3Upto11.Checks.Br09
import Zimin.F42.Z3Upto11.Checks.Br10
import Zimin.F42.Z3Upto11.Checks.Br11
import Zimin.F42.Z3Upto11.Checks.Ord0
import Zimin.F42.Z3Upto11.Checks.Ord1
import Zimin.F42.Z3Upto11.Checks.Ord2
import Zimin.F42.Z3Upto11.Checks.Ord3
import Zimin.F42.Z3Upto11.Checks.Ord4
import Zimin.F42.Z3Upto11.Checks.Ord5
import Zimin.F42.Z3Upto11.Checks.Ord6
import Zimin.F42.Z3Upto11.Checks.Ord7
import Zimin.F42.Z3Upto11.Checks.Ord8
import Zimin.F42.Z3Upto11.Checks.Ord9

/-!
# Z3Upto11 — completeness and exactness for all words of length ≤ 11

* `br_good` / `br_below` — the 12 branch check modules glued over adjacent intervals: every ID below 1499 passes `brOk`
  (both branches by `ShortCircuit.branch`, live children below 2559). `ord_good` — the 10 order/length modules glued
  over `[0, 2559)`; `len_eq`, `code_step`.
* `checkRows_below` — `F42.checkRows` (the check of `Certificate.lean`) of `rowsB` over the IDs 0 … 1498, through
  `ShortCircuit.checkRows_of_check`; the parent part comes from `checkParent_of_node` and the node and freeness facts of
  `Z3Prefix`.
* `complete11` — for every word `w` of length ≤ 11: `Free 3 w ↔ w ∈ words11`, by
  `closure_complete_upto` (root, and both extensions of every word of `words11` shorter than 11) and
  the freeness of the table words. `complete11_morphic` — the same for `MorphicFree 3`.
* `words11_sound`, `wordAt_addr` (the bridge to the real page getters), `cut_boundaries` (every cut
  branch below 1499 is a boundary word with the stored shortest suffix, `cut_boundary_entry`).

Nothing here concerns words of length ≥ 12, branches of IDs ≥ 1499 or IDs ≥ 3584.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Upto11.Complete11
open Words Z3Core Z3Table Z3Prefix Z3Upto11

/-- Every ID of `blockIds s k` lies in `[s, s + k)`. -/
theorem blockIds_bound : ∀ (k s : ℕ) (i : Fin 77381), i ∈ blockIds s k → s ≤ i.val ∧ i.val < s + k
  | 0, s, i, h => by simp [blockIds] at h
  | k + 1, s, i, h => by
    by_cases hs : s < 77381
    · simp only [blockIds, dif_pos hs, List.mem_cons] at h
      rcases h with he | hm
      · have hv : i.val = s := congrArg Fin.val he
        omega
      · have hb := blockIds_bound k (s + 1) i hm
        omega
    · simp only [blockIds, dif_neg hs] at h
      have hb := blockIds_bound k (s + 1) i h
      omega

theorem br_good : IGood brOkN 0 1499 :=
    igood_trans (igood_of_all brOkN 0 128 Checks.Br00.chunk_checked) <|
    igood_trans (igood_of_all brOkN 128 128 Checks.Br01.chunk_checked) <|
    igood_trans (igood_of_all brOkN 256 128 Checks.Br02.chunk_checked) <|
    igood_trans (igood_of_all brOkN 384 128 Checks.Br03.chunk_checked) <|
    igood_trans (igood_of_all brOkN 512 128 Checks.Br04.chunk_checked) <|
    igood_trans (igood_of_all brOkN 640 128 Checks.Br05.chunk_checked) <|
    igood_trans (igood_of_all brOkN 768 128 Checks.Br06.chunk_checked) <|
    igood_trans (igood_of_all brOkN 896 128 Checks.Br07.chunk_checked) <|
    igood_trans (igood_of_all brOkN 1024 128 Checks.Br08.chunk_checked) <|
    igood_trans (igood_of_all brOkN 1152 128 Checks.Br09.chunk_checked) <|
    igood_trans (igood_of_all brOkN 1280 128 Checks.Br10.chunk_checked) <|
    (igood_of_all brOkN 1408 91 Checks.Br11.chunk_checked)

theorem br_below : ∀ i : Fin 77381, i.val < 1499 → brOk i = true := by
  intro i hi
  have h := br_good i.val (Nat.zero_le _) hi
  unfold brOkN at h
  rw [dif_pos i.isLt] at h
  exact h

theorem ord_good : IGood ordOk 0 2559 :=
    igood_trans (igood_of_all ordOk 0 256 Checks.Ord0.chunk_checked) <|
    igood_trans (igood_of_all ordOk 256 256 Checks.Ord1.chunk_checked) <|
    igood_trans (igood_of_all ordOk 512 256 Checks.Ord2.chunk_checked) <|
    igood_trans (igood_of_all ordOk 768 256 Checks.Ord3.chunk_checked) <|
    igood_trans (igood_of_all ordOk 1024 256 Checks.Ord4.chunk_checked) <|
    igood_trans (igood_of_all ordOk 1280 256 Checks.Ord5.chunk_checked) <|
    igood_trans (igood_of_all ordOk 1536 256 Checks.Ord6.chunk_checked) <|
    igood_trans (igood_of_all ordOk 1792 256 Checks.Ord7.chunk_checked) <|
    igood_trans (igood_of_all ordOk 2048 256 Checks.Ord8.chunk_checked) <|
    (igood_of_all ordOk 2304 255 Checks.Ord9.chunk_checked)

theorem len_eq (k : ℕ) (hk : k < 2559) : (wordAt k).length = lenOf k := by
  have h := ord_good k (Nat.zero_le _) hk
  simp only [ordOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem code_step (k : ℕ) (hk : k + 1 < 2559) : code (wordAt k) < code (wordAt (k + 1)) := by
  have h := ord_good k (Nat.zero_le _) (by omega)
  simp only [ordOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  exact h.2.resolve_left (by omega)

theorem lenOf_hi (k : ℕ) (h1 : k < 2559) (h2 : 1499 ≤ k) : lenOf k = 11 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem lenOf_le (k : ℕ) (h1 : k < 2559) : lenOf k ≤ 11 := by
  unfold lenOf
  repeat' split
  all_goals omega

theorem wordAt_fin (j : Fin 77381) : wordAt j.val = (rowsB j).word := by
  unfold wordAt
  rw [dif_pos j.isLt]
  rfl

theorem wordAt_free (k : ℕ) (hk : k < 3584) : Words.Free 3 (wordAt k) := by
  unfold wordAt
  rw [dif_pos (by omega : k < 77381)]
  exact Upto3584.free_below ⟨k, by omega⟩ hk

/-- The parent test of `rowsB` is the parent test of `rowsP`: both read only word and parent. -/
theorem checkParent_eq (i : Fin 77381) : checkParent rowsB i = checkParent rowsP i := rfl

theorem checkRows_below : checkRows rowsB (idsBelow 1499) = true := by
  apply SuffixTest.ShortCircuit.checkRows_of_check
  unfold SuffixTest.ShortCircuit.check
  apply List.all_eq_true.mpr
  intro i hi
  have hlt : i.val < 1499 := by
    have hb := blockIds_bound 1499 0 i hi
    omega
  have hp0 : checkParent rowsP i = true :=
    checkParent_of_node (Upto3584.nodes_below i (by omega)) (Upto3584.free_below i (by omega))
  have hp : checkParent rowsB i = true := by rw [checkParent_eq]; exact hp0
  have hbr := br_below i hlt
  simp only [brOk, Bool.and_eq_true] at hbr
  simp only [SuffixTest.ShortCircuit.row, hp, hbr.1.1.1, hbr.1.1.2, Bool.and_true]

/-- One checked branch of an ID below 1499: the extension is a word of `words11` or contains Z₃. -/
theorem branch_step (i : Fin 77381) (b : Bool) (e : Branch 77381)
    (hb : SuffixTest.ShortCircuit.branch rowsB (rowsB i).word b e = true) (hl : liveLt 2559 e = true) :
    (rowsB i).word ++ [b] ∈ words11 ∨ Words.Contains 3 ((rowsB i).word ++ [b]) := by
  cases e with
  | live j =>
    left
    have hd : decide ((rowsB j).word = (rowsB i).word ++ [b]) = true := hb
    have he : (rowsB j).word = (rowsB i).word ++ [b] := of_decide_eq_true hd
    have hd2 : decide (j.val < 2559) = true := hl
    have hj : j.val < 2559 := of_decide_eq_true hd2
    refine List.mem_map.mpr ⟨j.val, List.mem_range.mpr hj, ?_⟩
    rw [← he]
    exact wordAt_fin j
  | cut h _z =>
    right
    have hc : (checkWitness ((rowsB i).word ++ [b]) h &&
        SuffixTest.ShortCircuit.shortest ((rowsB i).word ++ [b]) _z) = true := hb
    exact checkWitness_sound (Bool.and_eq_true_iff.mp hc).1
  | missing => simp [SuffixTest.ShortCircuit.branch] at hb

theorem root_mem : ([] : Word) ∈ words11 := by
  have h0 : wordAt 0 = [] := by decide
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), h0⟩

theorem closed_upto : ∀ u ∈ words11, u.length < 11 → ∀ b : Bool,
    u ++ [b] ∈ words11 ∨ Words.Contains 3 (u ++ [b]) := by
  intro u hu hlen b
  obtain ⟨k, hk, hku⟩ := List.mem_map.mp hu
  have hk' : k < 2559 := List.mem_range.mp hk
  have hlt : k < 1499 := by
    rcases Nat.lt_or_ge k 1499 with h | h
    · exact h
    · have h2 := lenOf_hi k hk' h
      have h1 := len_eq k hk'
      rw [hku] at h1
      omega
  have hk77 : k < 77381 := by omega
  have hw : u = (rowsB ⟨k, hk77⟩).word := by
    rw [← hku]
    exact wordAt_fin ⟨k, hk77⟩
  have hbr := br_below ⟨k, hk77⟩ hlt
  simp only [brOk, Bool.and_eq_true] at hbr
  rw [hw]
  cases b with
  | false => exact branch_step ⟨k, hk77⟩ false (rowsB ⟨k, hk77⟩).zero hbr.1.1.1 hbr.1.2
  | true => exact branch_step ⟨k, hk77⟩ true (rowsB ⟨k, hk77⟩).one hbr.1.1.2 hbr.2

theorem words11_sound : ∀ w ∈ words11, w.length ≤ 11 ∧ Words.Free 3 w := by
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  have hk' : k < 2559 := List.mem_range.mp hk
  refine ⟨?_, wordAt_free k (by omega)⟩
  rw [len_eq k hk']
  exact lenOf_le k hk'

theorem complete11 : ∀ w : Word, w.length ≤ 11 → (Words.Free 3 w ↔ w ∈ words11) := by
  intro w hw
  constructor
  · intro hf
    exact closure_complete_upto words11 11 root_mem closed_upto w hw hf
  · intro hm
    exact (words11_sound w hm).2

theorem complete11_morphic : ∀ w : Word, w.length ≤ 11 → (Words.MorphicFree 3 w ↔ w ∈ words11) := by
  intro w hw
  rw [← free_iff_morphic]
  exact complete11 w hw

theorem wordAt_addr : ∀ (p : Fin 14) (o : Fin 256), 256 * p.val + o.val < 2559 →
    wordAt (256 * p.val + o.val) = ((pageAt p).get o).row.word := by
  intro p o _h
  unfold wordAt
  rw [dif_pos (Upto1024.addr_lt p o)]
  exact congrArg (fun e => e.row.word) (Upto1024.getP_addr p o)

theorem cut_boundaries : ∀ i : Fin 77381, i.val < 1499 → ∀ (b : Bool) (h : Witness) (z : Word),
    branchAt i b = .cut h z →
      Boundary3 ((rowsP i).word ++ [b]) ∧ ShortestSuffix3 ((rowsP i).word ++ [b]) z := by
  intro i hi b h z he
  have hbr := br_below i hi
  simp only [brOk, Bool.and_eq_true] at hbr
  have hf : Words.Free 3 (rowsB i).word := Upto3584.free_below i (by omega)
  have hb : SuffixTest.ShortCircuit.branch rowsB (rowsB i).word b (branchAt i b) = true := by
    cases b
    · exact hbr.1.1.1
    · exact hbr.1.1.2
  rw [he, SuffixTest.ShortCircuit.branch_eq] at hb
  exact cut_boundary_entry hf hb
end Zimin.F42.Z3Upto11.Complete11
