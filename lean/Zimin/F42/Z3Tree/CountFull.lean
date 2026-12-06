import Zimin.F42.Z3Tree.FullTree

/-!
# Full tree — `CountFull`: no repetitions, exact counts by length, unique IDs

* `len_all`, `code_all` — the length of every table word is its class `lenOf3`, and the shortlex key `code` strictly
  increases along the IDs 0 … 77380 (`Z3Upto12` below 4219, `Zimin.F42.Z3Tree.FullTree.ord_all` from 4218);
* `wordsFull_nodup` — `wordsFull` has no repetitions (`nodup_of_key`);
* `len_le28` — every table word has length at most 28;
* `lenOf3_counts`, `wordsFull_counts` — for every `l ≤ 28` exactly `countsFull.getD l 0` table words have length `l`;
* `completeFull_ids` — every free binary word is the word of exactly one ID below 77381.

With `FullTree.completeFull` this is the statement: there are exactly 1, 2, 4, 8, 16, 32, 64, 120, 218, 384, 650, 1060,
1660, 2484, 3560, 4852, 6238, 7544, 8514, 8880, 8520, 7464, 5912, 4204, 2646, 1432, 640, 224, 48 binary words of length
0 … 28 without an instance of Z₃, and none longer.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.Z3Tree.CountFull
open Words Z3Core Z3Table Z3Prefix Z3Upto11 Z3Upto12 Z3Full SemFull

theorem len_all : ∀ k, k < 77381 → (wordAt3 k).length = lenOf3 k := len_of_ord Zimin.F42.Z3Tree.FullTree.ord_all

theorem code_all : ∀ k, k + 1 < 77381 → code (wordAt3 k) < code (wordAt3 (k + 1)) :=
  code_of_ord (Nat.le_refl _) Zimin.F42.Z3Tree.FullTree.ord_all

theorem wordsFull_nodup : wordsFull.Nodup := nodup_of_key wordAt3 code 77381 code_all

theorem len_le28 : ∀ w ∈ wordsFull, w.length ≤ 28 := by
  intro w hw
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
  rw [len_all k (List.mem_range.mp hk)]
  exact lenOf3_le28 k

theorem lenOf3_counts : ∀ l : ℕ, l ≤ 28 →
    ((List.range 77381).filter (fun k => decide (lenOf3 k = l))).length = countsFull.getD l 0
  | 0, _ => (count_of_iff lenOf3 0 0 1 77381 (by omega) (by omega)
      (fun k hk => cls0 k hk)).trans (by decide +kernel)
  | 1, _ => (count_of_iff lenOf3 1 1 3 77381 (by omega) (by omega)
      (fun k hk => cls1 k hk)).trans (by decide +kernel)
  | 2, _ => (count_of_iff lenOf3 2 3 7 77381 (by omega) (by omega)
      (fun k hk => cls2 k hk)).trans (by decide +kernel)
  | 3, _ => (count_of_iff lenOf3 3 7 15 77381 (by omega) (by omega)
      (fun k hk => cls3 k hk)).trans (by decide +kernel)
  | 4, _ => (count_of_iff lenOf3 4 15 31 77381 (by omega) (by omega)
      (fun k hk => cls4 k hk)).trans (by decide +kernel)
  | 5, _ => (count_of_iff lenOf3 5 31 63 77381 (by omega) (by omega)
      (fun k hk => cls5 k hk)).trans (by decide +kernel)
  | 6, _ => (count_of_iff lenOf3 6 63 127 77381 (by omega) (by omega)
      (fun k hk => cls6 k hk)).trans (by decide +kernel)
  | 7, _ => (count_of_iff lenOf3 7 127 247 77381 (by omega) (by omega)
      (fun k hk => cls7 k hk)).trans (by decide +kernel)
  | 8, _ => (count_of_iff lenOf3 8 247 465 77381 (by omega) (by omega)
      (fun k hk => cls8 k hk)).trans (by decide +kernel)
  | 9, _ => (count_of_iff lenOf3 9 465 849 77381 (by omega) (by omega)
      (fun k hk => cls9 k hk)).trans (by decide +kernel)
  | 10, _ => (count_of_iff lenOf3 10 849 1499 77381 (by omega) (by omega)
      (fun k hk => cls10 k hk)).trans (by decide +kernel)
  | 11, _ => (count_of_iff lenOf3 11 1499 2559 77381 (by omega) (by omega)
      (fun k hk => cls11 k hk)).trans (by decide +kernel)
  | 12, _ => (count_of_iff lenOf3 12 2559 4219 77381 (by omega) (by omega)
      (fun k hk => cls12 k hk)).trans (by decide +kernel)
  | 13, _ => (count_of_iff lenOf3 13 4219 6703 77381 (by omega) (by omega)
      (fun k hk => cls13 k hk)).trans (by decide +kernel)
  | 14, _ => (count_of_iff lenOf3 14 6703 10263 77381 (by omega) (by omega)
      (fun k hk => cls14 k hk)).trans (by decide +kernel)
  | 15, _ => (count_of_iff lenOf3 15 10263 15115 77381 (by omega) (by omega)
      (fun k hk => cls15 k hk)).trans (by decide +kernel)
  | 16, _ => (count_of_iff lenOf3 16 15115 21353 77381 (by omega) (by omega)
      (fun k hk => cls16 k hk)).trans (by decide +kernel)
  | 17, _ => (count_of_iff lenOf3 17 21353 28897 77381 (by omega) (by omega)
      (fun k hk => cls17 k hk)).trans (by decide +kernel)
  | 18, _ => (count_of_iff lenOf3 18 28897 37411 77381 (by omega) (by omega)
      (fun k hk => cls18 k hk)).trans (by decide +kernel)
  | 19, _ => (count_of_iff lenOf3 19 37411 46291 77381 (by omega) (by omega)
      (fun k hk => cls19 k hk)).trans (by decide +kernel)
  | 20, _ => (count_of_iff lenOf3 20 46291 54811 77381 (by omega) (by omega)
      (fun k hk => cls20 k hk)).trans (by decide +kernel)
  | 21, _ => (count_of_iff lenOf3 21 54811 62275 77381 (by omega) (by omega)
      (fun k hk => cls21 k hk)).trans (by decide +kernel)
  | 22, _ => (count_of_iff lenOf3 22 62275 68187 77381 (by omega) (by omega)
      (fun k hk => cls22 k hk)).trans (by decide +kernel)
  | 23, _ => (count_of_iff lenOf3 23 68187 72391 77381 (by omega) (by omega)
      (fun k hk => cls23 k hk)).trans (by decide +kernel)
  | 24, _ => (count_of_iff lenOf3 24 72391 75037 77381 (by omega) (by omega)
      (fun k hk => cls24 k hk)).trans (by decide +kernel)
  | 25, _ => (count_of_iff lenOf3 25 75037 76469 77381 (by omega) (by omega)
      (fun k hk => cls25 k hk)).trans (by decide +kernel)
  | 26, _ => (count_of_iff lenOf3 26 76469 77109 77381 (by omega) (by omega)
      (fun k hk => cls26 k hk)).trans (by decide +kernel)
  | 27, _ => (count_of_iff lenOf3 27 77109 77333 77381 (by omega) (by omega)
      (fun k hk => cls27 k hk)).trans (by decide +kernel)
  | 28, _ => (count_of_iff lenOf3 28 77333 77381 77381 (by omega) (by omega)
      (fun k hk => cls28 k hk)).trans (by decide +kernel)
  | l + 29, h => absurd h (by omega)

theorem wordsFull_counts : ∀ l : ℕ, l ≤ 28 →
    (wordsFull.filter (fun w => w.length = l)).length = countsFull.getD l 0 := by
  intro l hl
  rw [← lenOf3_counts l hl]
  unfold wordsFull
  rw [List.filter_map, List.length_map]
  exact congrArg List.length (List.filter_congr (fun k hk => by
    show decide ((wordAt3 k).length = l) = decide (lenOf3 k = l)
    rw [len_all k (List.mem_range.mp hk)]))

theorem completeFull_ids : ∀ w : Word, Words.Free 3 w → ∃! k : ℕ, k < 77381 ∧ wordAt3 k = w := by
  intro w hf
  obtain ⟨k, hk, hkw⟩ := List.mem_map.mp ((Zimin.F42.Z3Tree.FullTree.completeFull w).mp hf)
  have hk' : k < 77381 := List.mem_range.mp hk
  refine ⟨k, ⟨hk', hkw⟩, ?_⟩
  intro k' hk2
  obtain ⟨hk2', hkw'⟩ := hk2
  rcases Nat.lt_trichotomy k' k with h | h | h
  · have hc := key_mono wordAt3 code 77381 code_all k' k h hk'
    rw [hkw, hkw'] at hc
    exact absurd hc (Nat.lt_irrefl _)
  · exact h
  · have hc := key_mono wordAt3 code 77381 code_all k k' h hk2'
    rw [hkw, hkw'] at hc
    exact absurd hc (Nat.lt_irrefl _)
end Zimin.F42.Z3Tree.CountFull
