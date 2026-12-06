import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.Below
open Words Z3Full

theorem part1_0 : (List.range' 512 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part1_1 : (List.range' 640 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part1_2 : (List.range' 768 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem part1_3 : (List.range' 896 128).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by decide +kernel
theorem range1 : (List.range' 512 512).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true := by
  have h1 : (List.range' 512 256).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 512) (n₁ := 128) (n₂ := 128) part1_0 part1_1
  have h2 : (List.range' 512 384).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 512) (n₁ := 256) (n₂ := 128) h1 part1_2
  have h3 : (List.range' 512 512).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 512) (n₁ := 384) (n₂ := 128) h2 part1_3
  exact h3
end Zimin.F42.LabelTables.GRange.Below
