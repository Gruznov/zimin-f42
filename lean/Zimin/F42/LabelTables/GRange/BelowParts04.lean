import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.Below
open Words Z3Full

theorem part4_0 : (List.range' 2048 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part4_1 : (List.range' 2176 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part4_2 : (List.range' 2304 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part4_3 : (List.range' 2432 127).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem range4 : (List.range' 2048 511).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by
  have h1 : (List.range' 2048 256).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 2048) (n₁ := 128) (n₂ := 128) part4_0 part4_1
  have h2 : (List.range' 2048 384).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 2048) (n₁ := 256) (n₂ := 128) h1 part4_2
  have h3 : (List.range' 2048 511).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 2048) (n₁ := 384) (n₂ := 127) h2 part4_3
  exact h3
end Zimin.F42.LabelTables.GRange.Below
