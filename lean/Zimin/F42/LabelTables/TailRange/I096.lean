import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part096_0 : (List.range' 73728 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part096_1 : (List.range' 73856 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part096_2 : (List.range' 73984 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part096_3 : (List.range' 74112 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part096_4 : (List.range' 74240 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part096_5 : (List.range' 74368 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval096 : (List.range' 73728 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 73728 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 73728) (n₁ := 128) (n₂ := 128) part096_0 part096_1
  have h002 : (List.range' 73728 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 73728) (n₁ := 256) (n₂ := 128) h001 part096_2
  have h003 : (List.range' 73728 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 73728) (n₁ := 384) (n₂ := 128) h002 part096_3
  have h004 : (List.range' 73728 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 73728) (n₁ := 512) (n₂ := 128) h003 part096_4
  have h005 : (List.range' 73728 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 73728) (n₁ := 640) (n₂ := 128) h004 part096_5
  exact h005
end Zimin.F42.LabelTables.TailRange
