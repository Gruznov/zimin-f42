import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part067_0 : (List.range' 51456 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part067_1 : (List.range' 51584 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part067_2 : (List.range' 51712 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part067_3 : (List.range' 51840 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part067_4 : (List.range' 51968 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part067_5 : (List.range' 52096 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval067 : (List.range' 51456 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 51456 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 51456) (n₁ := 128) (n₂ := 128) part067_0 part067_1
  have h002 : (List.range' 51456 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 51456) (n₁ := 256) (n₂ := 128) h001 part067_2
  have h003 : (List.range' 51456 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 51456) (n₁ := 384) (n₂ := 128) h002 part067_3
  have h004 : (List.range' 51456 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 51456) (n₁ := 512) (n₂ := 128) h003 part067_4
  have h005 : (List.range' 51456 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 51456) (n₁ := 640) (n₂ := 128) h004 part067_5
  exact h005
end Zimin.F42.LabelTables.TailRange
