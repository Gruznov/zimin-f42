import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part082_0 : (List.range' 62976 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part082_1 : (List.range' 63104 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part082_2 : (List.range' 63232 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part082_3 : (List.range' 63360 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part082_4 : (List.range' 63488 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part082_5 : (List.range' 63616 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval082 : (List.range' 62976 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 62976 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62976) (n₁ := 128) (n₂ := 128) part082_0 part082_1
  have h002 : (List.range' 62976 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62976) (n₁ := 256) (n₂ := 128) h001 part082_2
  have h003 : (List.range' 62976 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62976) (n₁ := 384) (n₂ := 128) h002 part082_3
  have h004 : (List.range' 62976 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62976) (n₁ := 512) (n₂ := 128) h003 part082_4
  have h005 : (List.range' 62976 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62976) (n₁ := 640) (n₂ := 128) h004 part082_5
  exact h005
end Zimin.F42.LabelTables.TailRange
