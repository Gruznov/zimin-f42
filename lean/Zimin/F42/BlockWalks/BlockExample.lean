import Zimin.F42.BlockWalks.Blocks
import Zimin.F42.BlockWalks.LoopExample

/-!
# Examples: `Ret(0⁷) = {1}` (Remark 4.5) and the block of `(01)⁷` (Example 4.9)

The word `(01)⁷` has eight links `⟨k, k, k + 7, ·⟩` (positions from `0`; the paper's `(i, i, i + 6)`), labelled
alternately `a = 0101010` and `b = 1010101`. Then `nxt(k) = k + 2` for `k ≤ 5` and the links `6`, `7` are final (the
paper's `7`, `8`); `(J(1), …, J(8)) = (3, 4, 5, 6, 7, 8, 8, 8)`; the only cut points are `0` and `8`, and the eight links
form one block. This is a check that the definitions describe the paper's blocks.
-/

namespace Zimin.F42.BlockWalks
open Words

/-- `Ret(0⁷) = {1}`: for `d ≥ 2` the first triple `(0⁷, 0⁷, 1)` of `Loop(0⁷, d)` already leads to `0⁷`. -/
theorem ret_z0 (d : ℕ) : Ret z0 d ↔ d = 1 := by
  constructor
  · rintro ⟨T, hT, hret⟩
    obtain ⟨h1, h7⟩ := dist_bounds z0_minimal hT.2.1
    have hT' := (example_loop_z0 h1 (show d ≤ 7 by simpa using h7)).2
    obtain rfl := (loop_exists_unique z0_minimal hT.2.1).unique hT hT'
    by_contra hne
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    exact hret (z0, z0, 1) (by simp [List.replicate_succ]) rfl
  · rintro rfl
    exact ⟨_, (example_loop_z0 le_rfl (by omega)).2, by simp⟩

/-- The labels `a = 0101010` and `b = 1010101`. -/
abbrev a01 : Word := [false, true, false, true, false, true, false]
abbrev b01 : Word := [true, false, true, false, true, false, true]

/-- The word `(01)⁷`. -/
abbrev w01 : Word := (List.replicate 7 [false, true]).flatten

theorem a01_minimal : FactorMinimal3 a01 := by
  refine ⟨⟨[false, true, false], [true], ⟨[false], [true], by simp [Instance], by simp, rfl⟩, by simp, rfl⟩, ?_⟩
  intro y _ hlt hy
  have := instance3_length hy; simp at hlt; omega

theorem b01_minimal : FactorMinimal3 b01 := by
  refine ⟨⟨[true, false, true], [false], ⟨[true], [false], by simp [Instance], by simp, rfl⟩, by simp, rfl⟩, ?_⟩
  intro y _ hlt hy
  have := instance3_length hy; simp at hlt; omega

/-- A label of length `7` at `p` that fits in the word is the link read from `p`: shorter factors are `Z₃`-free. -/
theorem firstLink_seven {W z : Word} {p : ℕ} (hz : FactorMinimal3 z) (hl : z.length = 7) (hN : p + 7 ≤ W.length)
    (hs : seg W p (p + 7) = z) : FirstLink W p ⟨p, p, p + 7, z⟩ := by
  refine ⟨rfl, hN, ?_, ?_, ?_, by simp [hl]⟩
  · show Contains 3 (seg W p (p + 7)); rw [hs]; exact ⟨z, hz.1, factor_refl _⟩
  · intro e he
    apply free3_of_length
    rw [seg_length]; simp at he; omega
  · show ShortestSuffix3 (seg W p (p + 7)) z; rw [hs]; exact minimal_self_shortest hz

/-- The link of `(01)⁷` at position `k`. -/
def link01 (k : ℕ) : Link := ⟨k, k, k + 7, if k % 2 = 0 then a01 else b01⟩

/-- The links of `(01)⁷`. -/
def L01 : List Link := (List.range' 0 8).map link01

theorem seg_w01 : ∀ k, k < 8 → seg w01 k (k + 7) = (link01 k).z := by decide

theorem scanFrom_w01 : ∀ n i, i + n = 8 → ScanFrom w01 i ((List.range' i n).map link01) := by
  intro n
  induction n with
  | zero => intro i hi; exact .stop (free3_of_length (by simp; omega))
  | succ n ih =>
    intro i hi
    rw [List.range'_succ, List.map_cons]
    have hz : FactorMinimal3 (link01 i).z := by
      unfold link01; split
      · exact a01_minimal
      · exact b01_minimal
    have hl : (link01 i).z.length = 7 := by unfold link01; split <;> rfl
    exact .link (firstLink_seven hz hl (by simp; omega) (seg_w01 i (by omega))) (ih (i + 1) (by omega))

/-- Example 4.9: the scan of `(01)⁷`, its `nxt`, `J`, cut points and blocks. -/
theorem example_block01 :
    IsScan w01 L01 ∧ (List.range 8).map (nxt L01) = [some 2, some 3, some 4, some 5, some 6, some 7, none, none] ∧
      (List.range' 1 8).map (J L01) = [3, 4, 5, 6, 7, 8, 8, 8] ∧ cuts L01 = [0, 8] ∧ blocks L01 = [List.range 8] :=
  ⟨scanFrom_w01 8 0 rfl, by decide, by decide, by decide, by decide⟩

end Zimin.F42.BlockWalks
