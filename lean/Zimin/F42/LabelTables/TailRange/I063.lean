import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part063_0 : (List.range' 48384 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part063_1 : (List.range' 48512 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part063_2 : (List.range' 48640 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part063_3 : (List.range' 48768 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part063_4 : (List.range' 48896 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part063_5 : (List.range' 49024 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval063 : (List.range' 48384 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 48384 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 48384) (n₁ := 128) (n₂ := 128) part063_0 part063_1
  have h002 : (List.range' 48384 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 48384) (n₁ := 256) (n₂ := 128) h001 part063_2
  have h003 : (List.range' 48384 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 48384) (n₁ := 384) (n₂ := 128) h002 part063_3
  have h004 : (List.range' 48384 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 48384) (n₁ := 512) (n₂ := 128) h003 part063_4
  have h005 : (List.range' 48384 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 48384) (n₁ := 640) (n₂ := 128) h004 part063_5
  exact h005
end Zimin.F42.LabelTables.TailRange
