import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part092_0 : (List.range' 70656 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part092_1 : (List.range' 70784 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part092_2 : (List.range' 70912 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part092_3 : (List.range' 71040 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part092_4 : (List.range' 71168 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part092_5 : (List.range' 71296 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval092 : (List.range' 70656 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 70656 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 70656) (n₁ := 128) (n₂ := 128) part092_0 part092_1
  have h002 : (List.range' 70656 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 70656) (n₁ := 256) (n₂ := 128) h001 part092_2
  have h003 : (List.range' 70656 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 70656) (n₁ := 384) (n₂ := 128) h002 part092_3
  have h004 : (List.range' 70656 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 70656) (n₁ := 512) (n₂ := 128) h003 part092_4
  have h005 : (List.range' 70656 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 70656) (n₁ := 640) (n₂ := 128) h004 part092_5
  exact h005
end Zimin.F42.LabelTables.TailRange
