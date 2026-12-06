import Zimin.F42.LabelDictionary.Dictionary
import Zimin.F42.LabelTables.Rank

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.RFamily.Sound
open Words Z3Full

theorem free_w : ∀ k, Free 3 (wordAt3 k) := LabelDictionary.free_wordAt3 Z3Tree.FullTree.free_all
theorem min_w : ∀ z ∈ (LabelDictionary.Trie.words LabelDictionary.Dict.dict), FactorMinimal3 z :=
  fun z hz => (LabelDictionary.labels_exact z).mp hz
theorem dict_len : (LabelDictionary.Trie.words LabelDictionary.Dict.dict).length = 3502 := LabelDictionary.Dict.labels_length
theorem table_witness_sound : ∀ {x r}, tWit rdict wordAt3 x r = true →
    x.1 < 3502 ∧ x.2.1 < 3502 ∧
    Triple ((LabelDictionary.Trie.words LabelDictionary.Dict.dict).getD x.1 [])
      ((LabelDictionary.Trie.words LabelDictionary.Dict.dict).getD x.2.1 []) x.2.2 := by
  intro x r hr
  obtain ⟨ha, hb, hT⟩ := tWit_triple Rank.forget_eq Rank.ann_ok free_w min_w hr
  rw [dict_len] at ha hb
  exact ⟨ha, hb, hT⟩
end Zimin.F42.LabelTables.RFamily.Sound
