import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part055_0 : (List.range' 42240 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part055_1 : (List.range' 42368 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part055_2 : (List.range' 42496 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part055_3 : (List.range' 42624 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part055_4 : (List.range' 42752 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part055_5 : (List.range' 42880 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval055 : (List.range' 42240 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 42240 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 42240) (n₁ := 128) (n₂ := 128) part055_0 part055_1
  have h002 : (List.range' 42240 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 42240) (n₁ := 256) (n₂ := 128) h001 part055_2
  have h003 : (List.range' 42240 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 42240) (n₁ := 384) (n₂ := 128) h002 part055_3
  have h004 : (List.range' 42240 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 42240) (n₁ := 512) (n₂ := 128) h003 part055_4
  have h005 : (List.range' 42240 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 42240) (n₁ := 640) (n₂ := 128) h004 part055_5
  exact h005
end Zimin.F42.LabelTables.TailRange
