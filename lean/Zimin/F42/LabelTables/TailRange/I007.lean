import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part007_0 : (List.range' 5376 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part007_1 : (List.range' 5504 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part007_2 : (List.range' 5632 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part007_3 : (List.range' 5760 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part007_4 : (List.range' 5888 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part007_5 : (List.range' 6016 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval007 : (List.range' 5376 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 5376 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 5376) (n₁ := 128) (n₂ := 128) part007_0 part007_1
  have h002 : (List.range' 5376 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 5376) (n₁ := 256) (n₂ := 128) h001 part007_2
  have h003 : (List.range' 5376 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 5376) (n₁ := 384) (n₂ := 128) h002 part007_3
  have h004 : (List.range' 5376 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 5376) (n₁ := 512) (n₂ := 128) h003 part007_4
  have h005 : (List.range' 5376 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 5376) (n₁ := 640) (n₂ := 128) h004 part007_5
  exact h005
end Zimin.F42.LabelTables.TailRange
