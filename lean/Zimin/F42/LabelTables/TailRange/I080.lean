import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part080_0 : (List.range' 61440 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part080_1 : (List.range' 61568 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part080_2 : (List.range' 61696 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part080_3 : (List.range' 61824 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part080_4 : (List.range' 61952 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part080_5 : (List.range' 62080 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval080 : (List.range' 61440 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 61440 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 61440) (n₁ := 128) (n₂ := 128) part080_0 part080_1
  have h002 : (List.range' 61440 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 61440) (n₁ := 256) (n₂ := 128) h001 part080_2
  have h003 : (List.range' 61440 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 61440) (n₁ := 384) (n₂ := 128) h002 part080_3
  have h004 : (List.range' 61440 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 61440) (n₁ := 512) (n₂ := 128) h003 part080_4
  have h005 : (List.range' 61440 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 61440) (n₁ := 640) (n₂ := 128) h004 part080_5
  exact h005
end Zimin.F42.LabelTables.TailRange
