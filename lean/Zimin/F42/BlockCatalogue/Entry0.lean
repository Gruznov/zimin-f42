import Zimin.F42.BlockCatalogue.Cover
import Zimin.F42.BlockWalks.QueueExample

/-!
# BlockCatalogue example: the entry `0⁷`

The tables on the single rank `0`: `Ret(0⁷) = {1}` with `Loop(0⁷, 1) = ((0⁷, 0⁷, 1))`, capacity `8`, length `7`. The
kernel runs the search (`entry0_check`): eight traces, distinct role sequences, the longest with eight roles, and the
largest advance per key is the single row `⟨0, 3502, 7, [0]⟩` of the weighted graph (entry `0`, exit `3502 + 0`,
labels `[0]`, weight `7`).

The theorems take a numbering `N` with `N.lab 0 = 0⁷` (`hlab`) and a capacity `κ` with `κ 0⁷ = 8` (`hκ`; `8 ≤ κ 0⁷`
in `entry0_exact`). The first-return table is complete on `[0]` (`ret0`, from `ret_z0`, `example_loop_z0` and
`loop_exists_unique`), so `entry0_cover` bounds every block walk with entry label `0⁷`. The row is attained by the
walk of `0¹⁴` (`entry0_exact`).
-/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

def A0 : List ℕ := [0]
def rt0 (i : ℕ) : List (ℕ × List NTri) := if i = 0 then [(1, [(0, 0, 1)])] else []
def kt0 (_ : ℕ) : ℕ := 8
def len0 (_ : ℕ) : ℕ := 7
def rows0 : List Row := [⟨0, 3502, 7, [0]⟩]

/-- The kernel runs the search from rank `0`: the rows and the statistics of the traces. -/
theorem entry0_check : checkFull A0 rt0 kt0 len0 0 rows0 (8, true, 8) = true := by decide +kernel

theorem check0 : checkOn A0 rt0 kt0 len0 0 rows0 = true := (checkFull_spec entry0_check).1

/-- Eight traces, distinct role sequences, the longest with eight roles. -/
theorem stats0 : (nTracesOn A0 rt0 kt0 len0 0).map traceStats = some (8, true, 8) := (checkFull_spec entry0_check).2

/-- The first-return table of `0⁷` is complete. -/
theorem ret0 (N : Numbering) (hlab : N.lab 0 = z0) : RetCompleteOn N A0 rt0 := by
  intro i hi d T hret hT
  rw [A0, List.mem_singleton] at hi
  subst hi
  rw [hlab] at hret hT
  obtain rfl : d = 1 := (ret_z0 d).mp hret
  obtain rfl : T = List.replicate 1 (z0, z0, 1) :=
    (loop_exists_unique z0_minimal hT.2.1).unique hT (example_loop_z0 le_rfl (by decide)).2
  have hrk : N.rk z0 = 0 := by rw [← hlab, N.rk_lab 0 (by decide)]
  simp [rt0, encT, hrk]

/-- For a capacity with `κ 0⁷ = 8` (`hκ`), every block walk with entry label `0⁷` has exit label `0⁷`, label set
`{0⁷}` and internal advance at most `7`. -/
theorem entry0_cover (N : Numbering) (hlab : N.lab 0 = z0) (κ : Word → ℕ) (hκ : κ z0 = 8) {W : List Step}
    (h : IsBlockWalk κ z0 W) : exitLabel W = some z0 ∧ (∀ u, labelSet W u ↔ u = z0) ∧ advance W ≤ 7 := by
  have hA : ∀ i ∈ A0, N.lab i = z0 := fun i hi => by rw [A0, List.mem_singleton] at hi; rw [hi, hlab]
  rw [← hlab] at h
  obtain ⟨r, hr, ⟨-, h2, h3⟩, h4⟩ := cover_of_checkOn N (A := A0) (by decide) (ret0 N hlab) κ
    (fun i hi => by rw [hA i hi, hκ]; rfl) (fun i hi => by rw [hA i hi]; rfl) check0 h
  rw [rows0, List.mem_singleton] at hr
  subst hr
  simp only [key, Nat.sub_self] at h2 h3
  change ((advance W : ℤ) ≤ 7) at h4
  refine ⟨by rw [h2, hlab], fun u => ?_, by exact_mod_cast h4⟩
  rw [h3 u]
  simp [hlab, eq_comm]

/-- The row is attained, for every capacity with `8 ≤ κ 0⁷` (`hκ`): the walk of `0¹⁴` is a block walk with its key and
advance `7` (`example_walk_z0`). -/
theorem entry0_exact (N : Numbering) (hlab : N.lab 0 = z0) (κ : Word → ℕ) (hκ : 8 ≤ κ z0) :
    ∃ r ∈ rows0, ∃ W, IsBlockWalk κ z0 W ∧ RowKey N r (key z0 W) ∧ (advance W : ℤ) = r.weight := by
  obtain ⟨hW, -, hexit, hadv⟩ := example_walk_z0 κ hκ
  have hall : ∀ s ∈ walkZ0, s.w = z0 := by
    intro s hs
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hs
    split <;> rfl
  refine ⟨_, List.mem_singleton_self _, walkZ0, hW, ⟨?_, ?_, fun u => ?_⟩, by rw [hadv]; rfl⟩
  · show z0 = N.lab 0; rw [hlab]
  · show exitLabel walkZ0 = some (N.lab (3502 - 3502)); rw [hexit, Nat.sub_self, hlab]
  · show (∃ s ∈ walkZ0, s.w = u) ↔ ∃ i ∈ [0], N.lab i = u
    simp only [List.mem_singleton, exists_eq_left, hlab]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact (hall s hs).symm
    · rintro rfl
      obtain ⟨s, hs, hsw⟩ := Option.map_eq_some_iff.mp hexit
      exact ⟨s, List.mem_of_getLast? hs, hsw⟩

/-- The block arcs of `G` with entry `in(0⁷)`, for a capacity with `κ 0⁷ = 8`: endpoints and label set of the row. -/
theorem entry0_keys (N : Numbering) (hlab : N.lab 0 = z0) (κ : Word → ℕ) (hκ : κ z0 = 8) {b : Word}
    {S : Word → Prop} (hk : (GArc.block z0 b S).IsArc κ) :
    ∃ r ∈ rows0, (GArc.block z0 b S).src = .inn (N.lab r.src) ∧ (GArc.block z0 b S).dst = .out (N.lab (r.dst - 3502)) ∧
      ∀ u, (GArc.block z0 b S).labels u ↔ ∃ i ∈ r.labels, N.lab i = u := by
  have hA : ∀ i ∈ A0, N.lab i = z0 := fun i hi => by rw [A0, List.mem_singleton] at hi; rw [hi, hlab]
  rw [← hlab] at hk ⊢
  obtain ⟨r, hr, hrk⟩ := keys_of_checkOn N (A := A0) (by decide) (ret0 N hlab) κ
    (fun i hi => by rw [hA i hi, hκ]; rfl) (fun i hi => by rw [hA i hi]; rfl) check0 hk
  exact ⟨r, hr, rowKey_block N hrk⟩

end Zimin.F42.BlockCatalogue
