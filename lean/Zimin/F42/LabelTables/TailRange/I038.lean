import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part038_0 : (List.range' 29184 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part038_1 : (List.range' 29312 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part038_2 : (List.range' 29440 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part038_3 : (List.range' 29568 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part038_4 : (List.range' 29696 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part038_5 : (List.range' 29824 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval038 : (List.range' 29184 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 29184 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29184) (n₁ := 128) (n₂ := 128) part038_0 part038_1
  have h002 : (List.range' 29184 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29184) (n₁ := 256) (n₂ := 128) h001 part038_2
  have h003 : (List.range' 29184 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29184) (n₁ := 384) (n₂ := 128) h002 part038_3
  have h004 : (List.range' 29184 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29184) (n₁ := 512) (n₂ := 128) h003 part038_4
  have h005 : (List.range' 29184 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29184) (n₁ := 640) (n₂ := 128) h004 part038_5
  exact h005
end Zimin.F42.LabelTables.TailRange
