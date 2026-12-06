import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part027_0 : (List.range' 20736 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part027_1 : (List.range' 20864 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part027_2 : (List.range' 20992 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part027_3 : (List.range' 21120 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part027_4 : (List.range' 21248 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part027_5 : (List.range' 21376 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval027 : (List.range' 20736 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 20736 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 20736) (n₁ := 128) (n₂ := 128) part027_0 part027_1
  have h002 : (List.range' 20736 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 20736) (n₁ := 256) (n₂ := 128) h001 part027_2
  have h003 : (List.range' 20736 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 20736) (n₁ := 384) (n₂ := 128) h002 part027_3
  have h004 : (List.range' 20736 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 20736) (n₁ := 512) (n₂ := 128) h003 part027_4
  have h005 : (List.range' 20736 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 20736) (n₁ := 640) (n₂ := 128) h004 part027_5
  exact h005
end Zimin.F42.LabelTables.TailRange
