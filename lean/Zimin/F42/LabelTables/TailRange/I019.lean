import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part019_0 : (List.range' 14592 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part019_1 : (List.range' 14720 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part019_2 : (List.range' 14848 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part019_3 : (List.range' 14976 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part019_4 : (List.range' 15104 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part019_5 : (List.range' 15232 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval019 : (List.range' 14592 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 14592 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 14592) (n₁ := 128) (n₂ := 128) part019_0 part019_1
  have h002 : (List.range' 14592 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 14592) (n₁ := 256) (n₂ := 128) h001 part019_2
  have h003 : (List.range' 14592 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 14592) (n₁ := 384) (n₂ := 128) h002 part019_3
  have h004 : (List.range' 14592 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 14592) (n₁ := 512) (n₂ := 128) h003 part019_4
  have h005 : (List.range' 14592 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 14592) (n₁ := 640) (n₂ := 128) h004 part019_5
  exact h005
end Zimin.F42.LabelTables.TailRange
