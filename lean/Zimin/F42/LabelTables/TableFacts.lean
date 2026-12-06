import Zimin.F42.LabelDictionary.Dictionary
import Zimin.F42.LabelTables.Tables

set_option maxRecDepth 100000
namespace Zimin.F42.LabelTables
open Words Z3Full
open LabelDictionary (labelOf)

theorem triple_labels : ∀ y z lam, Triple y z lam → ∃ a b : Fin 3502, labelOf a = y ∧ labelOf b = z := by
  intro y z lam h
  obtain ⟨hy, B, hB, hS, -⟩ := h
  obtain ⟨a, ha, -⟩ := LabelDictionary.labelOf_covers y hy
  obtain ⟨b, hb, -⟩ := LabelDictionary.labelOf_covers z (boundary_shortest_minimal hB hS)
  exact ⟨a, b, ha, hb⟩
theorem tripList_nodup : tripList.Nodup := by
  have hp : tripList.Pairwise TripLt := (tsorted_sound triTree 0 1073741824 tables_sorted).1
  refine hp.imp ?_
  intro a b h e
  subst e
  exact tripLt_irrefl _ h
theorem tripList_length : tripList.length = 77016 :=
  (size_eq triTree).symm.trans tables_size
theorem g_max : (∀ t, gTab t ≤ 22) ∧ ∃ t, gTab t = 22 := by
  refine ⟨fun t => ?_, ⟨882, by decide⟩, tables_g882⟩
  have h := all_getD tables_gbound (by decide) t.val
  exact of_decide_eq_true h
theorem tables_shape : gList.length = 3502 ∧ tList.length = 3502 ∧
    tripList.Pairwise TripLt :=
  ⟨cntIs_sound gList 3502 tables_gcnt, cntIs_sound tList 3502 tables_tcnt,
    (tsorted_sound triTree 0 1073741824 tables_sorted).1⟩
end Zimin.F42.LabelTables
