import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part030_0 : (List.range' 23040 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part030_1 : (List.range' 23168 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part030_2 : (List.range' 23296 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part030_3 : (List.range' 23424 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part030_4 : (List.range' 23552 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part030_5 : (List.range' 23680 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval030 : (List.range' 23040 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 23040 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23040) (n₁ := 128) (n₂ := 128) part030_0 part030_1
  have h002 : (List.range' 23040 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23040) (n₁ := 256) (n₂ := 128) h001 part030_2
  have h003 : (List.range' 23040 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23040) (n₁ := 384) (n₂ := 128) h002 part030_3
  have h004 : (List.range' 23040 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23040) (n₁ := 512) (n₂ := 128) h003 part030_4
  have h005 : (List.range' 23040 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23040) (n₁ := 640) (n₂ := 128) h004 part030_5
  exact h005
end Zimin.F42.LabelTables.TailRange
