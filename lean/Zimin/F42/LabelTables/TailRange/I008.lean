import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part008_0 : (List.range' 6144 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part008_1 : (List.range' 6272 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part008_2 : (List.range' 6400 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part008_3 : (List.range' 6528 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part008_4 : (List.range' 6656 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part008_5 : (List.range' 6784 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval008 : (List.range' 6144 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 6144 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6144) (n₁ := 128) (n₂ := 128) part008_0 part008_1
  have h002 : (List.range' 6144 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6144) (n₁ := 256) (n₂ := 128) h001 part008_2
  have h003 : (List.range' 6144 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6144) (n₁ := 384) (n₂ := 128) h002 part008_3
  have h004 : (List.range' 6144 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6144) (n₁ := 512) (n₂ := 128) h003 part008_4
  have h005 : (List.range' 6144 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6144) (n₁ := 640) (n₂ := 128) h004 part008_5
  exact h005
end Zimin.F42.LabelTables.TailRange
