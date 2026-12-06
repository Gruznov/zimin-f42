import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part052_0 : (List.range' 39936 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part052_1 : (List.range' 40064 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part052_2 : (List.range' 40192 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part052_3 : (List.range' 40320 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part052_4 : (List.range' 40448 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part052_5 : (List.range' 40576 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval052 : (List.range' 39936 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 39936 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39936) (n₁ := 128) (n₂ := 128) part052_0 part052_1
  have h002 : (List.range' 39936 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39936) (n₁ := 256) (n₂ := 128) h001 part052_2
  have h003 : (List.range' 39936 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39936) (n₁ := 384) (n₂ := 128) h002 part052_3
  have h004 : (List.range' 39936 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39936) (n₁ := 512) (n₂ := 128) h003 part052_4
  have h005 : (List.range' 39936 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39936) (n₁ := 640) (n₂ := 128) h004 part052_5
  exact h005
end Zimin.F42.LabelTables.TailRange
