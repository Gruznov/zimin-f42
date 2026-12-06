import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part076_0 : (List.range' 58368 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part076_1 : (List.range' 58496 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part076_2 : (List.range' 58624 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part076_3 : (List.range' 58752 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part076_4 : (List.range' 58880 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part076_5 : (List.range' 59008 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval076 : (List.range' 58368 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 58368 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 58368) (n₁ := 128) (n₂ := 128) part076_0 part076_1
  have h002 : (List.range' 58368 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 58368) (n₁ := 256) (n₂ := 128) h001 part076_2
  have h003 : (List.range' 58368 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 58368) (n₁ := 384) (n₂ := 128) h002 part076_3
  have h004 : (List.range' 58368 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 58368) (n₁ := 512) (n₂ := 128) h003 part076_4
  have h005 : (List.range' 58368 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 58368) (n₁ := 640) (n₂ := 128) h004 part076_5
  exact h005
end Zimin.F42.LabelTables.TailRange
