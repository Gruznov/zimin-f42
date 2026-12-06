import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part098_0 : (List.range' 75264 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part098_1 : (List.range' 75392 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part098_2 : (List.range' 75520 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part098_3 : (List.range' 75648 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part098_4 : (List.range' 75776 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part098_5 : (List.range' 75904 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval098 : (List.range' 75264 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 75264 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 75264) (n₁ := 128) (n₂ := 128) part098_0 part098_1
  have h002 : (List.range' 75264 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 75264) (n₁ := 256) (n₂ := 128) h001 part098_2
  have h003 : (List.range' 75264 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 75264) (n₁ := 384) (n₂ := 128) h002 part098_3
  have h004 : (List.range' 75264 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 75264) (n₁ := 512) (n₂ := 128) h003 part098_4
  have h005 : (List.range' 75264 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 75264) (n₁ := 640) (n₂ := 128) h004 part098_5
  exact h005
end Zimin.F42.LabelTables.TailRange
