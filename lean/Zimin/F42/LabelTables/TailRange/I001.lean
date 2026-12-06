import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part001_0 : (List.range' 768 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part001_1 : (List.range' 896 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part001_2 : (List.range' 1024 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part001_3 : (List.range' 1152 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part001_4 : (List.range' 1280 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part001_5 : (List.range' 1408 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval001 : (List.range' 768 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 768 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 768) (n₁ := 128) (n₂ := 128) part001_0 part001_1
  have h002 : (List.range' 768 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 768) (n₁ := 256) (n₂ := 128) h001 part001_2
  have h003 : (List.range' 768 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 768) (n₁ := 384) (n₂ := 128) h002 part001_3
  have h004 : (List.range' 768 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 768) (n₁ := 512) (n₂ := 128) h003 part001_4
  have h005 : (List.range' 768 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 768) (n₁ := 640) (n₂ := 128) h004 part001_5
  exact h005
end Zimin.F42.LabelTables.TailRange
