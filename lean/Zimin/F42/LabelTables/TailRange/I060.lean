import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part060_0 : (List.range' 46080 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part060_1 : (List.range' 46208 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part060_2 : (List.range' 46336 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part060_3 : (List.range' 46464 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part060_4 : (List.range' 46592 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part060_5 : (List.range' 46720 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval060 : (List.range' 46080 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 46080 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46080) (n₁ := 128) (n₂ := 128) part060_0 part060_1
  have h002 : (List.range' 46080 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46080) (n₁ := 256) (n₂ := 128) h001 part060_2
  have h003 : (List.range' 46080 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46080) (n₁ := 384) (n₂ := 128) h002 part060_3
  have h004 : (List.range' 46080 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46080) (n₁ := 512) (n₂ := 128) h003 part060_4
  have h005 : (List.range' 46080 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46080) (n₁ := 640) (n₂ := 128) h004 part060_5
  exact h005
end Zimin.F42.LabelTables.TailRange
