import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part028_0 : (List.range' 21504 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part028_1 : (List.range' 21632 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part028_2 : (List.range' 21760 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part028_3 : (List.range' 21888 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part028_4 : (List.range' 22016 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part028_5 : (List.range' 22144 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval028 : (List.range' 21504 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 21504 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 21504) (n₁ := 128) (n₂ := 128) part028_0 part028_1
  have h002 : (List.range' 21504 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 21504) (n₁ := 256) (n₂ := 128) h001 part028_2
  have h003 : (List.range' 21504 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 21504) (n₁ := 384) (n₂ := 128) h002 part028_3
  have h004 : (List.range' 21504 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 21504) (n₁ := 512) (n₂ := 128) h003 part028_4
  have h005 : (List.range' 21504 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 21504) (n₁ := 640) (n₂ := 128) h004 part028_5
  exact h005
end Zimin.F42.LabelTables.TailRange
