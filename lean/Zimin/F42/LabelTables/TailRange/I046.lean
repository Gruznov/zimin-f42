import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part046_0 : (List.range' 35328 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part046_1 : (List.range' 35456 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part046_2 : (List.range' 35584 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part046_3 : (List.range' 35712 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part046_4 : (List.range' 35840 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part046_5 : (List.range' 35968 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval046 : (List.range' 35328 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 35328 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 35328) (n₁ := 128) (n₂ := 128) part046_0 part046_1
  have h002 : (List.range' 35328 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 35328) (n₁ := 256) (n₂ := 128) h001 part046_2
  have h003 : (List.range' 35328 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 35328) (n₁ := 384) (n₂ := 128) h002 part046_3
  have h004 : (List.range' 35328 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 35328) (n₁ := 512) (n₂ := 128) h003 part046_4
  have h005 : (List.range' 35328 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 35328) (n₁ := 640) (n₂ := 128) h004 part046_5
  exact h005
end Zimin.F42.LabelTables.TailRange
