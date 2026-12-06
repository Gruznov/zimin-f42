import Zimin.F42.LabelTables.TailRange.All
import Zimin.F42.LabelTables.TailRange.Facts

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables
open Words Z3Full

open LabelDictionary (labelOf)
open TailRange.Facts

theorem tail_greatest : ∀ t : Fin 3502, Greatest (TailLen (labelOf t)) (tTab t) := by
  intro t
  have ht : t.val < (LabelDictionary.Trie.words LabelDictionary.Dict.dict).length := by rw [dict_len]; exact t.isLt
  obtain ⟨r, hr⟩ := l_wits t.val t.isLt
  exact ⟨lWit_tail Rank.forget_eq Rank.ann_ok free_w hr,
    fun x hx => tail_le Rank.ann_ok min_w LabelDictionary.Count.free_iff tail_all ht hx⟩
end Zimin.F42.LabelTables
