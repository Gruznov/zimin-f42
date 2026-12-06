import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part071_0 : (List.range' 54528 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part071_1 : (List.range' 54656 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part071_2 : (List.range' 54784 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part071_3 : (List.range' 54912 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part071_4 : (List.range' 55040 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part071_5 : (List.range' 55168 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval071 : (List.range' 54528 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 54528 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 54528) (n₁ := 128) (n₂ := 128) part071_0 part071_1
  have h002 : (List.range' 54528 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 54528) (n₁ := 256) (n₂ := 128) h001 part071_2
  have h003 : (List.range' 54528 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 54528) (n₁ := 384) (n₂ := 128) h002 part071_3
  have h004 : (List.range' 54528 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 54528) (n₁ := 512) (n₂ := 128) h003 part071_4
  have h005 : (List.range' 54528 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 54528) (n₁ := 640) (n₂ := 128) h004 part071_5
  exact h005
end Zimin.F42.LabelTables.TailRange
