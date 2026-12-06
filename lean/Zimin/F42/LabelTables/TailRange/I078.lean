import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part078_0 : (List.range' 59904 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part078_1 : (List.range' 60032 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part078_2 : (List.range' 60160 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part078_3 : (List.range' 60288 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part078_4 : (List.range' 60416 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part078_5 : (List.range' 60544 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval078 : (List.range' 59904 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 59904 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59904) (n₁ := 128) (n₂ := 128) part078_0 part078_1
  have h002 : (List.range' 59904 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59904) (n₁ := 256) (n₂ := 128) h001 part078_2
  have h003 : (List.range' 59904 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59904) (n₁ := 384) (n₂ := 128) h002 part078_3
  have h004 : (List.range' 59904 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59904) (n₁ := 512) (n₂ := 128) h003 part078_4
  have h005 : (List.range' 59904 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59904) (n₁ := 640) (n₂ := 128) h004 part078_5
  exact h005
end Zimin.F42.LabelTables.TailRange
