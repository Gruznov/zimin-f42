import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part006_0 : (List.range' 4608 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part006_1 : (List.range' 4736 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part006_2 : (List.range' 4864 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part006_3 : (List.range' 4992 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part006_4 : (List.range' 5120 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part006_5 : (List.range' 5248 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval006 : (List.range' 4608 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 4608 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 4608) (n₁ := 128) (n₂ := 128) part006_0 part006_1
  have h002 : (List.range' 4608 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 4608) (n₁ := 256) (n₂ := 128) h001 part006_2
  have h003 : (List.range' 4608 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 4608) (n₁ := 384) (n₂ := 128) h002 part006_3
  have h004 : (List.range' 4608 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 4608) (n₁ := 512) (n₂ := 128) h003 part006_4
  have h005 : (List.range' 4608 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 4608) (n₁ := 640) (n₂ := 128) h004 part006_5
  exact h005
end Zimin.F42.LabelTables.TailRange
