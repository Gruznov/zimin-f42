import Zimin.F42.BlockCatalogue.UpperRuntimeOK
import Zimin.F42.BlockCatalogue.UpperIndex
import Zimin.F42.LabelGraph.Numeric

namespace Zimin.F42.BlockCatalogue.FastCover
open Words Zimin.F42 Zimin.F42.BlockWalks Zimin.F42.LabelGraph

/-- Coverage of all word-level walks arriving at one canonical rank. -/
def CoversRank (t : ℕ) : Prop :=
  ∀ W, IsBlockWalk (κN dict) (dict.lab t) W →
    ∃ r ∈ blockRows, RowKey dict r (key (dict.lab t) W) ∧ (advance W : ℤ) ≤ r.weight

/-- A batch can share one true-return check (including the flipped ranks) among all its entries. -/
def linksBoth (scope : List ℕ) (global localRT : ℕ → Dists) : Bool :=
  scope.all fun i => decide (i < 3502 ∧ global i = localRT i ∧ (global (flipRank i)).map flipReturn = localRT i)

theorem pair_covered {global localRT : ℕ → Dists} (hR : RetCompleteOn dict (List.range 3502) global)
    (scope ranks : List ℕ) (linked : linksBoth scope global localRT = true)
    (sub : ∀ i ∈ ranks, i ∈ scope) (t fuel : ℕ) (ht : t < 3502) (rows actual : List LabelGraph.Row)
    (source : ∀ r ∈ rows, r ∈ blockRows) (other : ∀ r ∈ actual, r ∈ blockRows)
    (mir : ∀ r ∈ rows, ∃ q ∈ actual, MirrorRow r q)
    (hc : checkAhead ranks localRT capAt lengthAt t rows fuel = true) : CoversRank t ∧ CoversRank (flipRank t) := by
  have hf (i : ℕ) (hi : i ∈ ranks) := of_decide_eq_true (List.all_eq_true.mp linked i (sub i hi))
  have hlocal : RetCompleteOn dict ranks localRT := by
    intro i hi d T hr hT
    rw [← (hf i hi).2.1]
    exact hR i (List.mem_range.mpr (hf i hi).1) d T hr hT
  constructor
  · intro W h
    obtain ⟨r, hr, hkey, hw⟩ := checkAhead_covers dict ranks localRT (κN dict) capAt lengthAt hlocal
      (fun i hi => capAt_ok i (hf i hi).1) (fun i hi => lengthAt_ok i (hf i hi).1) rows t fuel ht hc h
    exact ⟨r, source r hr, hkey, hw⟩
  · intro W h
    obtain ⟨r, hr, hkey, hw⟩ := checkAhead_covers_mirror dict ranks global localRT (κN dict) capAt lengthAt hR
      (fun i hi => (hf i hi).2.2)
      (fun i hi => (capAt_ok _ (flipRank_lt i)).trans (capAt_flip i (hf i hi).1))
      (fun i hi => (lengthAt_ok _ (flipRank_lt i)).trans (lengthAt_flip i (hf i hi).1))
      rows actual mir t fuel ht hc h
    exact ⟨r, other r hr, hkey, hw⟩

def RangePair (lo hi : ℕ) : Prop :=
  ∀ i, lo ≤ i → i < hi → CoversRank i ∧ CoversRank (flipRank i)

theorem onePair (i : ℕ) (h : CoversRank i ∧ CoversRank (flipRank i)) : RangePair i (i+1) := by
  intro j lo hi
  have : i = j := by omega
  exact this ▸ h

theorem joinPair {lo mid hi : ℕ} (left : RangePair lo mid) (right : RangePair mid hi) : RangePair lo hi := by
  intro i h1 h2
  by_cases hm : i < mid
  · exact left i h1 hm
  · exact right i (by omega) h2

theorem covers_of_half (allRanks : RangePair 0 1751) {x : Word} {W : List Step}
    (hw : IsBlockWalk (κN dict) x W) :
    ∃ r ∈ blockRows, RowKey dict r (key x W) ∧ (advance W : ℤ) ≤ r.weight := by
  have hx : FactorMinimal3 x := by
    cases W with
    | nil => cases hw.1
    | cons s rest =>
      have head : s.w = x := (show s.w = x ∧ s.rho = [] ∧ s.f = false from by simpa using hw.1).1
      exact head ▸ (hw.2.1 s (by simp)).1
  let i := dict.rk x
  have hi : i < 3502 := dict.rk_lt x hx
  have one : CoversRank i := by
    by_cases small : i < 1751
    · exact (allRanks i (Nat.zero_le i) small).1
    · have low : flipRank i < 1751 := by unfold flipRank; omega
      simpa only [flipRank_twice i hi] using (allRanks (flipRank i) (Nat.zero_le _) low).2
  have he : dict.lab i = x := dict.lab_rk x hx
  rw [← he] at hw ⊢
  exact one W hw

end Zimin.F42.BlockCatalogue.FastCover
