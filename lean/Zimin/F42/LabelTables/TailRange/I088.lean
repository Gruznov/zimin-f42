import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part088_0 : (List.range' 67584 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part088_1 : (List.range' 67712 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part088_2 : (List.range' 67840 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part088_3 : (List.range' 67968 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part088_4 : (List.range' 68096 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part088_5 : (List.range' 68224 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval088 : (List.range' 67584 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 67584 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 67584) (n₁ := 128) (n₂ := 128) part088_0 part088_1
  have h002 : (List.range' 67584 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 67584) (n₁ := 256) (n₂ := 128) h001 part088_2
  have h003 : (List.range' 67584 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 67584) (n₁ := 384) (n₂ := 128) h002 part088_3
  have h004 : (List.range' 67584 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 67584) (n₁ := 512) (n₂ := 128) h003 part088_4
  have h005 : (List.range' 67584 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 67584) (n₁ := 640) (n₂ := 128) h004 part088_5
  exact h005
end Zimin.F42.LabelTables.TailRange
