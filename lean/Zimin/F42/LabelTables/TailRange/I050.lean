import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part050_0 : (List.range' 38400 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part050_1 : (List.range' 38528 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part050_2 : (List.range' 38656 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part050_3 : (List.range' 38784 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part050_4 : (List.range' 38912 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part050_5 : (List.range' 39040 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval050 : (List.range' 38400 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 38400 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 38400) (n₁ := 128) (n₂ := 128) part050_0 part050_1
  have h002 : (List.range' 38400 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 38400) (n₁ := 256) (n₂ := 128) h001 part050_2
  have h003 : (List.range' 38400 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 38400) (n₁ := 384) (n₂ := 128) h002 part050_3
  have h004 : (List.range' 38400 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 38400) (n₁ := 512) (n₂ := 128) h003 part050_4
  have h005 : (List.range' 38400 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 38400) (n₁ := 640) (n₂ := 128) h004 part050_5
  exact h005
end Zimin.F42.LabelTables.TailRange
