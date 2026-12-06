import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part048_0 : (List.range' 36864 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part048_1 : (List.range' 36992 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part048_2 : (List.range' 37120 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part048_3 : (List.range' 37248 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part048_4 : (List.range' 37376 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part048_5 : (List.range' 37504 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval048 : (List.range' 36864 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 36864 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36864) (n₁ := 128) (n₂ := 128) part048_0 part048_1
  have h002 : (List.range' 36864 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36864) (n₁ := 256) (n₂ := 128) h001 part048_2
  have h003 : (List.range' 36864 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36864) (n₁ := 384) (n₂ := 128) h002 part048_3
  have h004 : (List.range' 36864 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36864) (n₁ := 512) (n₂ := 128) h003 part048_4
  have h005 : (List.range' 36864 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36864) (n₁ := 640) (n₂ := 128) h004 part048_5
  exact h005
end Zimin.F42.LabelTables.TailRange
