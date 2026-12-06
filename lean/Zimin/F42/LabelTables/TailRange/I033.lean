import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part033_0 : (List.range' 25344 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part033_1 : (List.range' 25472 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part033_2 : (List.range' 25600 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part033_3 : (List.range' 25728 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part033_4 : (List.range' 25856 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part033_5 : (List.range' 25984 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval033 : (List.range' 25344 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 25344 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 25344) (n₁ := 128) (n₂ := 128) part033_0 part033_1
  have h002 : (List.range' 25344 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 25344) (n₁ := 256) (n₂ := 128) h001 part033_2
  have h003 : (List.range' 25344 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 25344) (n₁ := 384) (n₂ := 128) h002 part033_3
  have h004 : (List.range' 25344 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 25344) (n₁ := 512) (n₂ := 128) h003 part033_4
  have h005 : (List.range' 25344 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 25344) (n₁ := 640) (n₂ := 128) h004 part033_5
  exact h005
end Zimin.F42.LabelTables.TailRange
