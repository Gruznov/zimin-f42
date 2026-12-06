import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part043_0 : (List.range' 33024 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part043_1 : (List.range' 33152 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part043_2 : (List.range' 33280 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part043_3 : (List.range' 33408 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part043_4 : (List.range' 33536 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part043_5 : (List.range' 33664 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval043 : (List.range' 33024 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 33024 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33024) (n₁ := 128) (n₂ := 128) part043_0 part043_1
  have h002 : (List.range' 33024 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33024) (n₁ := 256) (n₂ := 128) h001 part043_2
  have h003 : (List.range' 33024 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33024) (n₁ := 384) (n₂ := 128) h002 part043_3
  have h004 : (List.range' 33024 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33024) (n₁ := 512) (n₂ := 128) h003 part043_4
  have h005 : (List.range' 33024 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 33024) (n₁ := 640) (n₂ := 128) h004 part043_5
  exact h005
end Zimin.F42.LabelTables.TailRange
