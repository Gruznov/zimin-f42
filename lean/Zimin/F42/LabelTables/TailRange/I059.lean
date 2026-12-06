import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part059_0 : (List.range' 45312 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part059_1 : (List.range' 45440 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part059_2 : (List.range' 45568 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part059_3 : (List.range' 45696 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part059_4 : (List.range' 45824 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part059_5 : (List.range' 45952 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval059 : (List.range' 45312 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 45312 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 45312) (n₁ := 128) (n₂ := 128) part059_0 part059_1
  have h002 : (List.range' 45312 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 45312) (n₁ := 256) (n₂ := 128) h001 part059_2
  have h003 : (List.range' 45312 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 45312) (n₁ := 384) (n₂ := 128) h002 part059_3
  have h004 : (List.range' 45312 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 45312) (n₁ := 512) (n₂ := 128) h003 part059_4
  have h005 : (List.range' 45312 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 45312) (n₁ := 640) (n₂ := 128) h004 part059_5
  exact h005
end Zimin.F42.LabelTables.TailRange
