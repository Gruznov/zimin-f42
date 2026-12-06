import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part086_0 : (List.range' 66048 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part086_1 : (List.range' 66176 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part086_2 : (List.range' 66304 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part086_3 : (List.range' 66432 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part086_4 : (List.range' 66560 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part086_5 : (List.range' 66688 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval086 : (List.range' 66048 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 66048 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66048) (n₁ := 128) (n₂ := 128) part086_0 part086_1
  have h002 : (List.range' 66048 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66048) (n₁ := 256) (n₂ := 128) h001 part086_2
  have h003 : (List.range' 66048 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66048) (n₁ := 384) (n₂ := 128) h002 part086_3
  have h004 : (List.range' 66048 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66048) (n₁ := 512) (n₂ := 128) h003 part086_4
  have h005 : (List.range' 66048 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66048) (n₁ := 640) (n₂ := 128) h004 part086_5
  exact h005
end Zimin.F42.LabelTables.TailRange
