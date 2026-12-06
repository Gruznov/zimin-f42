import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part002_0 : (List.range' 1536 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part002_1 : (List.range' 1664 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part002_2 : (List.range' 1792 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part002_3 : (List.range' 1920 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part002_4 : (List.range' 2048 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part002_5 : (List.range' 2176 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval002 : (List.range' 1536 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 1536 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1536) (n₁ := 128) (n₂ := 128) part002_0 part002_1
  have h002 : (List.range' 1536 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1536) (n₁ := 256) (n₂ := 128) h001 part002_2
  have h003 : (List.range' 1536 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1536) (n₁ := 384) (n₂ := 128) h002 part002_3
  have h004 : (List.range' 1536 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1536) (n₁ := 512) (n₂ := 128) h003 part002_4
  have h005 : (List.range' 1536 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 1536) (n₁ := 640) (n₂ := 128) h004 part002_5
  exact h005
end Zimin.F42.LabelTables.TailRange
