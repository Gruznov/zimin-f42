import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part075_0 : (List.range' 57600 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part075_1 : (List.range' 57728 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part075_2 : (List.range' 57856 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part075_3 : (List.range' 57984 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part075_4 : (List.range' 58112 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part075_5 : (List.range' 58240 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval075 : (List.range' 57600 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 57600 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 57600) (n₁ := 128) (n₂ := 128) part075_0 part075_1
  have h002 : (List.range' 57600 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 57600) (n₁ := 256) (n₂ := 128) h001 part075_2
  have h003 : (List.range' 57600 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 57600) (n₁ := 384) (n₂ := 128) h002 part075_3
  have h004 : (List.range' 57600 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 57600) (n₁ := 512) (n₂ := 128) h003 part075_4
  have h005 : (List.range' 57600 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 57600) (n₁ := 640) (n₂ := 128) h004 part075_5
  exact h005
end Zimin.F42.LabelTables.TailRange
