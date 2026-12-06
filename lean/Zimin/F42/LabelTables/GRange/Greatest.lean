import Zimin.F42.LabelTables.GRange.UpperAll
import Zimin.F42.LabelTables.GRange.Facts
import Zimin.F42.Z3Tree.CountFull

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables
open Words Z3Full

open LabelDictionary (labelOf)
open GRange.Facts

theorem g_greatest : ∀ t : Fin 3502, Greatest (Adv (labelOf t)) (gTab t) := by
  intro t
  have ht : t.val < (LabelDictionary.Trie.words LabelDictionary.Dict.dict).length := by rw [dict_len]; exact t.isLt
  obtain ⟨r, hr⟩ := g_wits t.val t.isLt
  exact ⟨gWit_adv Rank.forget_eq Rank.ann_ok free_w min_w hr,
    fun x hx => GRange.g_adv_le Rank.ann_ok LabelDictionary.boundary_pairs (GRange.upper_all Z3Tree.CountFull.len_all) ht hx⟩
end Zimin.F42.LabelTables
