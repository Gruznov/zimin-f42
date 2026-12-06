import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part058_0 : (List.range' 44544 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part058_1 : (List.range' 44672 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part058_2 : (List.range' 44800 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part058_3 : (List.range' 44928 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part058_4 : (List.range' 45056 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part058_5 : (List.range' 45184 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval058 : (List.range' 44544 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 44544 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 44544) (n₁ := 128) (n₂ := 128) part058_0 part058_1
  have h002 : (List.range' 44544 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 44544) (n₁ := 256) (n₂ := 128) h001 part058_2
  have h003 : (List.range' 44544 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 44544) (n₁ := 384) (n₂ := 128) h002 part058_3
  have h004 : (List.range' 44544 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 44544) (n₁ := 512) (n₂ := 128) h003 part058_4
  have h005 : (List.range' 44544 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 44544) (n₁ := 640) (n₂ := 128) h004 part058_5
  exact h005
end Zimin.F42.LabelTables.TailRange
