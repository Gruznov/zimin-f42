import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part057_0 : (List.range' 43776 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part057_1 : (List.range' 43904 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part057_2 : (List.range' 44032 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part057_3 : (List.range' 44160 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part057_4 : (List.range' 44288 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part057_5 : (List.range' 44416 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval057 : (List.range' 43776 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 43776 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 43776) (n₁ := 128) (n₂ := 128) part057_0 part057_1
  have h002 : (List.range' 43776 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 43776) (n₁ := 256) (n₂ := 128) h001 part057_2
  have h003 : (List.range' 43776 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 43776) (n₁ := 384) (n₂ := 128) h002 part057_3
  have h004 : (List.range' 43776 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 43776) (n₁ := 512) (n₂ := 128) h003 part057_4
  have h005 : (List.range' 43776 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 43776) (n₁ := 640) (n₂ := 128) h004 part057_5
  exact h005
end Zimin.F42.LabelTables.TailRange
