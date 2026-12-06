import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.Below
open Words Z3Full

theorem part3_0 : (List.range' 1536 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part3_1 : (List.range' 1664 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part3_2 : (List.range' 1792 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part3_3 : (List.range' 1920 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem range3 : (List.range' 1536 512).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by
  have h1 : (List.range' 1536 256).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 1536) (n₁ := 128) (n₂ := 128) part3_0 part3_1
  have h2 : (List.range' 1536 384).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 1536) (n₁ := 256) (n₂ := 128) h1 part3_2
  have h3 : (List.range' 1536 512).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 1536) (n₁ := 384) (n₂ := 128) h2 part3_3
  exact h3
end Zimin.F42.LabelTables.GRange.Below
