import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part064_0 : (List.range' 49152 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part064_1 : (List.range' 49280 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part064_2 : (List.range' 49408 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part064_3 : (List.range' 49536 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part064_4 : (List.range' 49664 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part064_5 : (List.range' 49792 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval064 : (List.range' 49152 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 49152 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49152) (n₁ := 128) (n₂ := 128) part064_0 part064_1
  have h002 : (List.range' 49152 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49152) (n₁ := 256) (n₂ := 128) h001 part064_2
  have h003 : (List.range' 49152 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49152) (n₁ := 384) (n₂ := 128) h002 part064_3
  have h004 : (List.range' 49152 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49152) (n₁ := 512) (n₂ := 128) h003 part064_4
  have h005 : (List.range' 49152 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 49152) (n₁ := 640) (n₂ := 128) h004 part064_5
  exact h005
end Zimin.F42.LabelTables.TailRange
