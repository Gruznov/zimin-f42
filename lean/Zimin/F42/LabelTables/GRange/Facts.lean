import Zimin.F42.LabelDictionary.Dictionary
import Zimin.F42.LabelTables.Rank
import Zimin.F42.LabelTables.WitParts.G

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.Facts
open Words Z3Full

theorem free_w : ∀ k, Free 3 (wordAt3 k) := LabelDictionary.free_wordAt3 Z3Tree.FullTree.free_all
theorem min_w : ∀ z ∈ (LabelDictionary.Trie.words LabelDictionary.Dict.dict), FactorMinimal3 z :=
  fun z hz => (LabelDictionary.labels_exact z).mp hz
theorem dict_len : (LabelDictionary.Trie.words LabelDictionary.Dict.dict).length = 3502 := LabelDictionary.Dict.labels_length
theorem g_wits : ∀ n, n < 3502 → ∃ r, gWit rdict wordAt3 n r = true :=
  fun n h => seqAll_sound _ 0 Wit.G.ok n (Nat.zero_le n) h
end Zimin.F42.LabelTables.GRange.Facts
