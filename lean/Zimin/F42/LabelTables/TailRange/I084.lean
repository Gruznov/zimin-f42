import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part084_0 : (List.range' 64512 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part084_1 : (List.range' 64640 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part084_2 : (List.range' 64768 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part084_3 : (List.range' 64896 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part084_4 : (List.range' 65024 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part084_5 : (List.range' 65152 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval084 : (List.range' 64512 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 64512 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 64512) (n₁ := 128) (n₂ := 128) part084_0 part084_1
  have h002 : (List.range' 64512 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 64512) (n₁ := 256) (n₂ := 128) h001 part084_2
  have h003 : (List.range' 64512 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 64512) (n₁ := 384) (n₂ := 128) h002 part084_3
  have h004 : (List.range' 64512 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 64512) (n₁ := 512) (n₂ := 128) h003 part084_4
  have h005 : (List.range' 64512 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 64512) (n₁ := 640) (n₂ := 128) h004 part084_5
  exact h005
end Zimin.F42.LabelTables.TailRange
