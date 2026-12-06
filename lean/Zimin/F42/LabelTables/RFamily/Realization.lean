import Zimin.F42.LabelTables.RFamily.All
import Zimin.F42.LabelTables.RFamily.Sound

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables
open Words Z3Full

open LabelDictionary (labelOf)

theorem trip_bounds : ∀ x ∈ tripList, x.1 < 3502 ∧ x.2.1 < 3502 := by
  intro x hx
  obtain ⟨r, hr⟩ := wit_all x hx
  have h := RFamily.Sound.table_witness_sound hr
  exact ⟨h.1, h.2.1⟩
theorem triple_of_mem_tripList : ∀ (a b : Fin 3502) (lam : ℕ),
    (a.val, b.val, lam) ∈ tripList → Triple (labelOf a) (labelOf b) lam := by
  intro a b lam h
  obtain ⟨r, hr⟩ := wit_all _ h
  exact (RFamily.Sound.table_witness_sound hr).2.2
end Zimin.F42.LabelTables
