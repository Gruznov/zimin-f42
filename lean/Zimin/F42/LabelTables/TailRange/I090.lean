import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part090_0 : (List.range' 69120 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part090_1 : (List.range' 69248 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part090_2 : (List.range' 69376 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part090_3 : (List.range' 69504 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part090_4 : (List.range' 69632 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part090_5 : (List.range' 69760 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval090 : (List.range' 69120 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 69120 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69120) (n₁ := 128) (n₂ := 128) part090_0 part090_1
  have h002 : (List.range' 69120 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69120) (n₁ := 256) (n₂ := 128) h001 part090_2
  have h003 : (List.range' 69120 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69120) (n₁ := 384) (n₂ := 128) h002 part090_3
  have h004 : (List.range' 69120 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69120) (n₁ := 512) (n₂ := 128) h003 part090_4
  have h005 : (List.range' 69120 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69120) (n₁ := 640) (n₂ := 128) h004 part090_5
  exact h005
end Zimin.F42.LabelTables.TailRange
