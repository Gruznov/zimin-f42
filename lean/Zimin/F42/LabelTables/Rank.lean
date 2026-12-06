import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Dict

/-!
# Label data — Rank: the annotated trie is the dictionary, with the ranks of `Dict.labels`

`forget_eq`: forgetting the annotations of `rdict` gives `Dict.dict` exactly.
`ann_ok`: the annotation found for the label of position `i` of `Dict.dict.words` is `(i, gList[i], tList[i])`, for all
3502 positions and with the three lists of equal length. With `find_rank` (Defs) the ranks are those of `labelOf`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.Rank

theorem forget_eq : teq (RTrie.forget rdict) LabelDictionary.Dict.dict = true := by decide +kernel
theorem ann_ok : annChk rdict (LabelDictionary.Trie.words LabelDictionary.Dict.dict) gList tList 0 = true := by decide +kernel
end Zimin.F42.LabelTables.Rank
