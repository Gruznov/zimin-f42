import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part085_0 : (List.range' 65280 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part085_1 : (List.range' 65408 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part085_2 : (List.range' 65536 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part085_3 : (List.range' 65664 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part085_4 : (List.range' 65792 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part085_5 : (List.range' 65920 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval085 : (List.range' 65280 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 65280 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 65280) (n₁ := 128) (n₂ := 128) part085_0 part085_1
  have h002 : (List.range' 65280 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 65280) (n₁ := 256) (n₂ := 128) h001 part085_2
  have h003 : (List.range' 65280 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 65280) (n₁ := 384) (n₂ := 128) h002 part085_3
  have h004 : (List.range' 65280 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 65280) (n₁ := 512) (n₂ := 128) h003 part085_4
  have h005 : (List.range' 65280 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 65280) (n₁ := 640) (n₂ := 128) h004 part085_5
  exact h005
end Zimin.F42.LabelTables.TailRange
