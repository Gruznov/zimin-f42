import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part000_0 : (List.range' 0 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part000_1 : (List.range' 128 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part000_2 : (List.range' 256 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part000_3 : (List.range' 384 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part000_4 : (List.range' 512 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part000_5 : (List.range' 640 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval000 : (List.range' 0 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 0 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 0) (n₁ := 128) (n₂ := 128) part000_0 part000_1
  have h002 : (List.range' 0 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 0) (n₁ := 256) (n₂ := 128) h001 part000_2
  have h003 : (List.range' 0 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 0) (n₁ := 384) (n₂ := 128) h002 part000_3
  have h004 : (List.range' 0 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 0) (n₁ := 512) (n₂ := 128) h003 part000_4
  have h005 : (List.range' 0 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 0) (n₁ := 640) (n₂ := 128) h004 part000_5
  exact h005
end Zimin.F42.LabelTables.TailRange
