import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part004_0 : (List.range' 3072 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part004_1 : (List.range' 3200 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part004_2 : (List.range' 3328 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part004_3 : (List.range' 3456 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part004_4 : (List.range' 3584 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part004_5 : (List.range' 3712 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval004 : (List.range' 3072 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 3072 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 3072) (n₁ := 128) (n₂ := 128) part004_0 part004_1
  have h002 : (List.range' 3072 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 3072) (n₁ := 256) (n₂ := 128) h001 part004_2
  have h003 : (List.range' 3072 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 3072) (n₁ := 384) (n₂ := 128) h002 part004_3
  have h004 : (List.range' 3072 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 3072) (n₁ := 512) (n₂ := 128) h003 part004_4
  have h005 : (List.range' 3072 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 3072) (n₁ := 640) (n₂ := 128) h004 part004_5
  exact h005
end Zimin.F42.LabelTables.TailRange
