import Zimin.F42.BlockCatalogue.CapacityVerified
import Zimin.F42.BlockCatalogue.CapacityTable

/-! Finite fact 3.14 for the canonical dictionary. A set of compatible offsets of the declared
size is exhibited for each label, and all such sets are bounded by that size. -/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

private theorem certified_witness (z : Word) (hz : FactorMinimal3 z) :
    CapSet z (CapacityCert.witness z) ∧ ∀ D, CapSet z D → D.length ≤ (CapacityCert.witness z).length := by
  have hg := CapacityCert.treeCheck_sound CapacityCert.all_checked z ((LabelDictionary.labels_exact z).2 hz)
  exact CapacityCert.check_sound (by simpa only [List.nil_append, CapacityCert.good] using hg)

theorem cap_bound : ∀ z, FactorMinimal3 z → ∀ D, CapSet z D → D.length ≤ κN dict z := by
  intro z hz D hD
  rw [κN_eq_witness z hz]
  exact (certified_witness z hz).2 D hD

theorem cap_attained : ∀ z, FactorMinimal3 z → Cap z (κN dict z) := by
  intro z hz
  exact ⟨CapacityCert.witness z, (certified_witness z hz).1, (κN_eq_witness z hz).symm⟩

private theorem sum_capacities : (LabelDictionary.labels.map (κN dict)).sum = 7032 := by
  have hm : LabelDictionary.labels.map (κN dict) = kapList :=
    List.map_congr_left fun z hz => κN_eq_witness z ((LabelDictionary.labels_exact z).1 hz)
  rw [hm]
  exact cap_counts.2.2.2

/-- The numerical bound in Lemma 4.15, including unfinished search nodes. -/
theorem kept_length_le_7032 {x : Word} {P : List Step} (h : Kept (κN dict) x P) : P.length ≤ 7032 := by
  rw [← sum_capacities]
  exact kept_length_le h _ LabelDictionary.labels_nodup fun s hs =>
    (LabelDictionary.labels_exact s.w).2 ((kept_iff.mp h).2.1 s hs).1

theorem walk_length_le_7032 {x : Word} {W : List Step} (h : IsBlockWalk (κN dict) x W) :
    W.length ≤ 7032 := kept_length_le_7032 (recorded_iff.mpr h).1

end Zimin.F42.BlockCatalogue
