import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part094_0 : (List.range' 72192 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part094_1 : (List.range' 72320 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part094_2 : (List.range' 72448 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part094_3 : (List.range' 72576 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part094_4 : (List.range' 72704 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part094_5 : (List.range' 72832 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval094 : (List.range' 72192 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 72192 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72192) (n₁ := 128) (n₂ := 128) part094_0 part094_1
  have h002 : (List.range' 72192 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72192) (n₁ := 256) (n₂ := 128) h001 part094_2
  have h003 : (List.range' 72192 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72192) (n₁ := 384) (n₂ := 128) h002 part094_3
  have h004 : (List.range' 72192 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72192) (n₁ := 512) (n₂ := 128) h003 part094_4
  have h005 : (List.range' 72192 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 72192) (n₁ := 640) (n₂ := 128) h004 part094_5
  exact h005
end Zimin.F42.LabelTables.TailRange
