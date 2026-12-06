import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part077_0 : (List.range' 59136 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part077_1 : (List.range' 59264 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part077_2 : (List.range' 59392 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part077_3 : (List.range' 59520 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part077_4 : (List.range' 59648 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part077_5 : (List.range' 59776 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval077 : (List.range' 59136 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 59136 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59136) (n₁ := 128) (n₂ := 128) part077_0 part077_1
  have h002 : (List.range' 59136 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59136) (n₁ := 256) (n₂ := 128) h001 part077_2
  have h003 : (List.range' 59136 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59136) (n₁ := 384) (n₂ := 128) h002 part077_3
  have h004 : (List.range' 59136 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59136) (n₁ := 512) (n₂ := 128) h003 part077_4
  have h005 : (List.range' 59136 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 59136) (n₁ := 640) (n₂ := 128) h004 part077_5
  exact h005
end Zimin.F42.LabelTables.TailRange
