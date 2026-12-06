import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part072_0 : (List.range' 55296 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part072_1 : (List.range' 55424 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part072_2 : (List.range' 55552 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part072_3 : (List.range' 55680 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part072_4 : (List.range' 55808 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part072_5 : (List.range' 55936 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval072 : (List.range' 55296 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 55296 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 55296) (n₁ := 128) (n₂ := 128) part072_0 part072_1
  have h002 : (List.range' 55296 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 55296) (n₁ := 256) (n₂ := 128) h001 part072_2
  have h003 : (List.range' 55296 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 55296) (n₁ := 384) (n₂ := 128) h002 part072_3
  have h004 : (List.range' 55296 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 55296) (n₁ := 512) (n₂ := 128) h003 part072_4
  have h005 : (List.range' 55296 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 55296) (n₁ := 640) (n₂ := 128) h004 part072_5
  exact h005
end Zimin.F42.LabelTables.TailRange
