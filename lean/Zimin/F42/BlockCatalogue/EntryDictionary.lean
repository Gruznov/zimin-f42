import Zimin.F42.BlockCatalogue.Entry0
import Zimin.F42.BlockCatalogue.Entry5
import Zimin.F42.LabelGraph.Words
import Zimin.F42.LabelTables.Rank

/-! The numbering of the dictionary and the dictionary lookups for the two BlockCatalogue examples. -/

namespace Zimin.F42.BlockCatalogue
open Words Zimin.F42 Zimin.F42.BlockWalks

/-- The canonical numbering used by the rows of the weighted graph. -/
noncomputable def dict : Numbering where
  lab i := LabelDictionary.labels.getD i []
  rk z := (LabelGraph.res z).val
  rk_lt z _ := (LabelGraph.res z).isLt
  lab_rk _ hz := LabelGraph.labelOf_res hz
  rk_lab i hi := congrArg Fin.val (LabelGraph.res_labelOf (⟨i, hi⟩ : Fin 3502))
  lab_minimal i hi := LabelDictionary.labelOf_minimal ⟨i, hi⟩

theorem dict_lab_labelOf (i : Fin 3502) : dict.lab i.val = LabelDictionary.labelOf i := rfl

theorem dict_lab0 : dict.lab 0 = z0 := LabelDictionary.Dict.label_first

theorem dict_ret0 : RetCompleteOn dict A0 rt0 := ret0 dict dict_lab0

/-- Look up the 21 words in the annotated trie and compare the stored ranks.
The rank theorem identifies every successful lookup with the word of that rank. -/
private theorem entry5_rank_lookups :
    ∀ i ∈ A5, (LabelTables.RTrie.find LabelTables.rdict (w5 i)).map Prod.fst = some i := by
  decide +kernel

theorem dict_lab5 : ∀ i ∈ A5, dict.lab i = w5 i := by
  intro i hi
  have hk := entry5_rank_lookups i hi
  cases hf : LabelTables.RTrie.find LabelTables.rdict (w5 i) with
  | none => simp [hf] at hk
  | some a =>
    have hr : a.1 = i := by simpa [hf] using hk
    have hw := (LabelTables.find_rank LabelTables.Rank.forget_eq LabelTables.Rank.ann_ok hf).2.1
    change LabelDictionary.Dict.dict.words.getD i [] = w5 i
    simpa only [hr] using hw

theorem dict_len5 (i : ℕ) (hi : i ∈ A5) : (dict.lab i).length = len5 i :=
  congrArg List.length (dict_lab5 i hi)

end Zimin.F42.BlockCatalogue
