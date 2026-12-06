import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part095_0 : (List.range' 72960 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part095_1 : (List.range' 73088 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part095_2 : (List.range' 73216 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part095_3 : (List.range' 73344 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part095_4 : (List.range' 73472 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part095_5 : (List.range' 73600 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval095 : (List.range' 72960 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 72960 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72960) (n₁ := 128) (n₂ := 128) part095_0 part095_1
  have h002 : (List.range' 72960 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72960) (n₁ := 256) (n₂ := 128) h001 part095_2
  have h003 : (List.range' 72960 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72960) (n₁ := 384) (n₂ := 128) h002 part095_3
  have h004 : (List.range' 72960 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72960) (n₁ := 512) (n₂ := 128) h003 part095_4
  have h005 : (List.range' 72960 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72960) (n₁ := 640) (n₂ := 128) h004 part095_5
  exact h005
end Zimin.F42.LabelTables.TailRange
