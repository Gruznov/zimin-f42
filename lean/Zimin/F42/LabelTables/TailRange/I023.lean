import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part023_0 : (List.range' 17664 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part023_1 : (List.range' 17792 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part023_2 : (List.range' 17920 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part023_3 : (List.range' 18048 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part023_4 : (List.range' 18176 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part023_5 : (List.range' 18304 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval023 : (List.range' 17664 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 17664 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 17664) (n₁ := 128) (n₂ := 128) part023_0 part023_1
  have h002 : (List.range' 17664 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 17664) (n₁ := 256) (n₂ := 128) h001 part023_2
  have h003 : (List.range' 17664 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 17664) (n₁ := 384) (n₂ := 128) h002 part023_3
  have h004 : (List.range' 17664 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 17664) (n₁ := 512) (n₂ := 128) h003 part023_4
  have h005 : (List.range' 17664 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 17664) (n₁ := 640) (n₂ := 128) h004 part023_5
  exact h005
end Zimin.F42.LabelTables.TailRange
