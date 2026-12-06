import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part044_0 : (List.range' 33792 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part044_1 : (List.range' 33920 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part044_2 : (List.range' 34048 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part044_3 : (List.range' 34176 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part044_4 : (List.range' 34304 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part044_5 : (List.range' 34432 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval044 : (List.range' 33792 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 33792 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33792) (n₁ := 128) (n₂ := 128) part044_0 part044_1
  have h002 : (List.range' 33792 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33792) (n₁ := 256) (n₂ := 128) h001 part044_2
  have h003 : (List.range' 33792 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33792) (n₁ := 384) (n₂ := 128) h002 part044_3
  have h004 : (List.range' 33792 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33792) (n₁ := 512) (n₂ := 128) h003 part044_4
  have h005 : (List.range' 33792 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33792) (n₁ := 640) (n₂ := 128) h004 part044_5
  exact h005
end Zimin.F42.LabelTables.TailRange
