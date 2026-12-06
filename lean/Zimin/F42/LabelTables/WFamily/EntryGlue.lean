import Zimin.F42.LabelTables.Defs

namespace Zimin.F42.LabelTables.WFamily
open Words

/-- Check two consecutive intervals of one descriptor and concatenate their emitted pairs. -/
theorem all_entriesOf_split {q : ℕ} {w : ℕ → Word} {d : ℕ → Branch q × Branch q}
    {f : Word × Word → Bool} {s m n : ℕ}
    (ha : (LabelDictionary.entriesOf w d s m).all f = true)
    (hb : (LabelDictionary.entriesOf w d (s + m) n).all f = true) :
    (LabelDictionary.entriesOf w d s (m + n)).all f = true := by
  unfold LabelDictionary.entriesOf at ha hb ⊢
  rw [← List.range'_append_1, List.flatMap_append]
  exact all_app ha hb

end Zimin.F42.LabelTables.WFamily
