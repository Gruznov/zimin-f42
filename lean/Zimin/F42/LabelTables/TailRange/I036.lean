import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part036_0 : (List.range' 27648 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part036_1 : (List.range' 27776 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part036_2 : (List.range' 27904 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part036_3 : (List.range' 28032 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part036_4 : (List.range' 28160 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part036_5 : (List.range' 28288 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval036 : (List.range' 27648 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 27648 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 27648) (n₁ := 128) (n₂ := 128) part036_0 part036_1
  have h002 : (List.range' 27648 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 27648) (n₁ := 256) (n₂ := 128) h001 part036_2
  have h003 : (List.range' 27648 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 27648) (n₁ := 384) (n₂ := 128) h002 part036_3
  have h004 : (List.range' 27648 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 27648) (n₁ := 512) (n₂ := 128) h003 part036_4
  have h005 : (List.range' 27648 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 27648) (n₁ := 640) (n₂ := 128) h004 part036_5
  exact h005
end Zimin.F42.LabelTables.TailRange
