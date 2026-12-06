import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part032_0 : (List.range' 24576 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part032_1 : (List.range' 24704 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part032_2 : (List.range' 24832 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part032_3 : (List.range' 24960 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part032_4 : (List.range' 25088 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part032_5 : (List.range' 25216 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval032 : (List.range' 24576 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 24576 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 24576) (n₁ := 128) (n₂ := 128) part032_0 part032_1
  have h002 : (List.range' 24576 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 24576) (n₁ := 256) (n₂ := 128) h001 part032_2
  have h003 : (List.range' 24576 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 24576) (n₁ := 384) (n₂ := 128) h002 part032_3
  have h004 : (List.range' 24576 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 24576) (n₁ := 512) (n₂ := 128) h003 part032_4
  have h005 : (List.range' 24576 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 24576) (n₁ := 640) (n₂ := 128) h004 part032_5
  exact h005
end Zimin.F42.LabelTables.TailRange
