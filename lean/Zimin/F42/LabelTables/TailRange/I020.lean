import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part020_0 : (List.range' 15360 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part020_1 : (List.range' 15488 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part020_2 : (List.range' 15616 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part020_3 : (List.range' 15744 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part020_4 : (List.range' 15872 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part020_5 : (List.range' 16000 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval020 : (List.range' 15360 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 15360 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 15360) (n₁ := 128) (n₂ := 128) part020_0 part020_1
  have h002 : (List.range' 15360 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 15360) (n₁ := 256) (n₂ := 128) h001 part020_2
  have h003 : (List.range' 15360 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 15360) (n₁ := 384) (n₂ := 128) h002 part020_3
  have h004 : (List.range' 15360 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 15360) (n₁ := 512) (n₂ := 128) h003 part020_4
  have h005 : (List.range' 15360 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 15360) (n₁ := 640) (n₂ := 128) h004 part020_5
  exact h005
end Zimin.F42.LabelTables.TailRange
