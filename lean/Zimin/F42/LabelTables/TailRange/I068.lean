import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part068_0 : (List.range' 52224 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part068_1 : (List.range' 52352 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part068_2 : (List.range' 52480 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part068_3 : (List.range' 52608 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part068_4 : (List.range' 52736 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part068_5 : (List.range' 52864 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval068 : (List.range' 52224 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 52224 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52224) (n₁ := 128) (n₂ := 128) part068_0 part068_1
  have h002 : (List.range' 52224 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52224) (n₁ := 256) (n₂ := 128) h001 part068_2
  have h003 : (List.range' 52224 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52224) (n₁ := 384) (n₂ := 128) h002 part068_3
  have h004 : (List.range' 52224 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52224) (n₁ := 512) (n₂ := 128) h003 part068_4
  have h005 : (List.range' 52224 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52224) (n₁ := 640) (n₂ := 128) h004 part068_5
  exact h005
end Zimin.F42.LabelTables.TailRange
