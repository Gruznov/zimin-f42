import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part053_0 : (List.range' 40704 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part053_1 : (List.range' 40832 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part053_2 : (List.range' 40960 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part053_3 : (List.range' 41088 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part053_4 : (List.range' 41216 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part053_5 : (List.range' 41344 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval053 : (List.range' 40704 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 40704 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 40704) (n₁ := 128) (n₂ := 128) part053_0 part053_1
  have h002 : (List.range' 40704 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 40704) (n₁ := 256) (n₂ := 128) h001 part053_2
  have h003 : (List.range' 40704 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 40704) (n₁ := 384) (n₂ := 128) h002 part053_3
  have h004 : (List.range' 40704 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 40704) (n₁ := 512) (n₂ := 128) h003 part053_4
  have h005 : (List.range' 40704 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 40704) (n₁ := 640) (n₂ := 128) h004 part053_5
  exact h005
end Zimin.F42.LabelTables.TailRange
