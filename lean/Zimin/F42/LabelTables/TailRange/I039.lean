import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part039_0 : (List.range' 29952 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part039_1 : (List.range' 30080 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part039_2 : (List.range' 30208 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part039_3 : (List.range' 30336 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part039_4 : (List.range' 30464 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part039_5 : (List.range' 30592 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval039 : (List.range' 29952 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 29952 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29952) (n₁ := 128) (n₂ := 128) part039_0 part039_1
  have h002 : (List.range' 29952 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29952) (n₁ := 256) (n₂ := 128) h001 part039_2
  have h003 : (List.range' 29952 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29952) (n₁ := 384) (n₂ := 128) h002 part039_3
  have h004 : (List.range' 29952 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29952) (n₁ := 512) (n₂ := 128) h003 part039_4
  have h005 : (List.range' 29952 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 29952) (n₁ := 640) (n₂ := 128) h004 part039_5
  exact h005
end Zimin.F42.LabelTables.TailRange
