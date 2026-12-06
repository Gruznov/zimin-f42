import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part009_0 : (List.range' 6912 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part009_1 : (List.range' 7040 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part009_2 : (List.range' 7168 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part009_3 : (List.range' 7296 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part009_4 : (List.range' 7424 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part009_5 : (List.range' 7552 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval009 : (List.range' 6912 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 6912 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6912) (n₁ := 128) (n₂ := 128) part009_0 part009_1
  have h002 : (List.range' 6912 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6912) (n₁ := 256) (n₂ := 128) h001 part009_2
  have h003 : (List.range' 6912 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6912) (n₁ := 384) (n₂ := 128) h002 part009_3
  have h004 : (List.range' 6912 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6912) (n₁ := 512) (n₂ := 128) h003 part009_4
  have h005 : (List.range' 6912 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 6912) (n₁ := 640) (n₂ := 128) h004 part009_5
  exact h005
end Zimin.F42.LabelTables.TailRange
