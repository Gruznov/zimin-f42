import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.Below
open Words Z3Full

theorem part0_0 : (List.range' 0 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part0_1 : (List.range' 128 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part0_2 : (List.range' 256 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part0_3 : (List.range' 384 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem range0 : (List.range' 0 512).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by
  have h1 : (List.range' 0 256).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 0) (n₁ := 128) (n₂ := 128) part0_0 part0_1
  have h2 : (List.range' 0 384).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 0) (n₁ := 256) (n₂ := 128) h1 part0_2
  have h3 : (List.range' 0 512).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 0) (n₁ := 384) (n₂ := 128) h2 part0_3
  exact h3
end Zimin.F42.LabelTables.GRange.Below
