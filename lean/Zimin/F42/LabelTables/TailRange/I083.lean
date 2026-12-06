import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part083_0 : (List.range' 63744 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part083_1 : (List.range' 63872 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part083_2 : (List.range' 64000 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part083_3 : (List.range' 64128 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part083_4 : (List.range' 64256 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part083_5 : (List.range' 64384 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval083 : (List.range' 63744 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 63744 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 63744) (n₁ := 128) (n₂ := 128) part083_0 part083_1
  have h002 : (List.range' 63744 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 63744) (n₁ := 256) (n₂ := 128) h001 part083_2
  have h003 : (List.range' 63744 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 63744) (n₁ := 384) (n₂ := 128) h002 part083_3
  have h004 : (List.range' 63744 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 63744) (n₁ := 512) (n₂ := 128) h003 part083_4
  have h005 : (List.range' 63744 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 63744) (n₁ := 640) (n₂ := 128) h004 part083_5
  exact h005
end Zimin.F42.LabelTables.TailRange
