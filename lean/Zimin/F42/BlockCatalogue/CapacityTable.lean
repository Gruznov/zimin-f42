import Zimin.F42.BlockCatalogue.CapacityData
import Zimin.F42.BlockCatalogue.EntryDictionary

/-! Word lengths and candidate capacities for the actual dictionary, in its order. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

def kapList : List ℕ := LabelDictionary.labels.map fun z => (CapacityCert.witness z).length
def lenList : List ℕ := LabelDictionary.labels.map List.length
def κN (N : Numbering) (z : Word) : ℕ := kapList.getD (N.rk z) 0

private theorem map_getD_at {α β : Type} (f : α → β) (l : List α) (a : α) (b : β)
    (i : ℕ) (hi : i < l.length) : (l.map f).getD i b = f (l.getD i a) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]

theorem len_ok (i : ℕ) (hi : i < 3502) : lenList.getD i 0 = (dict.lab i).length :=
  map_getD_at List.length LabelDictionary.labels [] 0 i (LabelDictionary.labels_length.symm ▸ hi)

theorem κN_eq_witness (z : Word) (hz : FactorMinimal3 z) : κN dict z = (CapacityCert.witness z).length := by
  let i := dict.rk z
  have hi : i < LabelDictionary.labels.length := LabelDictionary.labels_length.symm ▸ dict.rk_lt z hz
  change (LabelDictionary.labels.map _).getD i 0 = _
  rw [map_getD_at _ _ [] 0 i hi]
  exact congrArg (fun u => (CapacityCert.witness u).length) (dict.lab_rk z hz)

theorem cap_counts : kapList.count 8 = 2 ∧ kapList.count 4 = 8 ∧ kapList.count 2 = 3492 ∧ kapList.sum = 7032 := by
  decide +kernel

theorem cap_zero : κN dict z0 = 8 := by rw [κN_eq_witness _ z0_minimal]; rfl

theorem cap_five (i : ℕ) (hi : i ∈ A5) : κN dict (dict.lab i) = 2 := by
  have hc : ∀ j ∈ A5, (CapacityCert.witness (w5 j)).length = 2 := by decide +kernel
  rw [κN_eq_witness _ (dict.lab_minimal i (A5_lt i hi)), dict_lab5 i hi]
  exact hc i hi

end Zimin.F42.BlockCatalogue
