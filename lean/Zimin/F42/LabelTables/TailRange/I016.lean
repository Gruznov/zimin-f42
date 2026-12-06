import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part016_0 : (List.range' 12288 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part016_1 : (List.range' 12416 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part016_2 : (List.range' 12544 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part016_3 : (List.range' 12672 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part016_4 : (List.range' 12800 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part016_5 : (List.range' 12928 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval016 : (List.range' 12288 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 12288 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 12288) (n₁ := 128) (n₂ := 128) part016_0 part016_1
  have h002 : (List.range' 12288 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 12288) (n₁ := 256) (n₂ := 128) h001 part016_2
  have h003 : (List.range' 12288 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 12288) (n₁ := 384) (n₂ := 128) h002 part016_3
  have h004 : (List.range' 12288 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 12288) (n₁ := 512) (n₂ := 128) h003 part016_4
  have h005 : (List.range' 12288 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 12288) (n₁ := 640) (n₂ := 128) h004 part016_5
  exact h005
end Zimin.F42.LabelTables.TailRange
