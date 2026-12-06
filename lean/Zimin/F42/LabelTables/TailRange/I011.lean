import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part011_0 : (List.range' 8448 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part011_1 : (List.range' 8576 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part011_2 : (List.range' 8704 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part011_3 : (List.range' 8832 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part011_4 : (List.range' 8960 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part011_5 : (List.range' 9088 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval011 : (List.range' 8448 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 8448 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 8448) (n₁ := 128) (n₂ := 128) part011_0 part011_1
  have h002 : (List.range' 8448 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 8448) (n₁ := 256) (n₂ := 128) h001 part011_2
  have h003 : (List.range' 8448 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 8448) (n₁ := 384) (n₂ := 128) h002 part011_3
  have h004 : (List.range' 8448 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 8448) (n₁ := 512) (n₂ := 128) h003 part011_4
  have h005 : (List.range' 8448 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 8448) (n₁ := 640) (n₂ := 128) h004 part011_5
  exact h005
end Zimin.F42.LabelTables.TailRange
