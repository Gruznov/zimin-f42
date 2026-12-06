import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part047_0 : (List.range' 36096 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part047_1 : (List.range' 36224 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part047_2 : (List.range' 36352 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part047_3 : (List.range' 36480 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part047_4 : (List.range' 36608 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part047_5 : (List.range' 36736 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval047 : (List.range' 36096 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 36096 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36096) (n₁ := 128) (n₂ := 128) part047_0 part047_1
  have h002 : (List.range' 36096 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36096) (n₁ := 256) (n₂ := 128) h001 part047_2
  have h003 : (List.range' 36096 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36096) (n₁ := 384) (n₂ := 128) h002 part047_3
  have h004 : (List.range' 36096 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36096) (n₁ := 512) (n₂ := 128) h003 part047_4
  have h005 : (List.range' 36096 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 36096) (n₁ := 640) (n₂ := 128) h004 part047_5
  exact h005
end Zimin.F42.LabelTables.TailRange
