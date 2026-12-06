import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part012_0 : (List.range' 9216 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part012_1 : (List.range' 9344 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part012_2 : (List.range' 9472 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part012_3 : (List.range' 9600 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part012_4 : (List.range' 9728 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part012_5 : (List.range' 9856 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval012 : (List.range' 9216 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 9216 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9216) (n₁ := 128) (n₂ := 128) part012_0 part012_1
  have h002 : (List.range' 9216 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9216) (n₁ := 256) (n₂ := 128) h001 part012_2
  have h003 : (List.range' 9216 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9216) (n₁ := 384) (n₂ := 128) h002 part012_3
  have h004 : (List.range' 9216 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9216) (n₁ := 512) (n₂ := 128) h003 part012_4
  have h005 : (List.range' 9216 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9216) (n₁ := 640) (n₂ := 128) h004 part012_5
  exact h005
end Zimin.F42.LabelTables.TailRange
