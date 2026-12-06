import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part065_0 : (List.range' 49920 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part065_1 : (List.range' 50048 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part065_2 : (List.range' 50176 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part065_3 : (List.range' 50304 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part065_4 : (List.range' 50432 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part065_5 : (List.range' 50560 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval065 : (List.range' 49920 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 49920 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49920) (n₁ := 128) (n₂ := 128) part065_0 part065_1
  have h002 : (List.range' 49920 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49920) (n₁ := 256) (n₂ := 128) h001 part065_2
  have h003 : (List.range' 49920 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49920) (n₁ := 384) (n₂ := 128) h002 part065_3
  have h004 : (List.range' 49920 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49920) (n₁ := 512) (n₂ := 128) h003 part065_4
  have h005 : (List.range' 49920 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49920) (n₁ := 640) (n₂ := 128) h004 part065_5
  exact h005
end Zimin.F42.LabelTables.TailRange
