import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part018_0 : (List.range' 13824 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part018_1 : (List.range' 13952 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part018_2 : (List.range' 14080 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part018_3 : (List.range' 14208 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part018_4 : (List.range' 14336 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part018_5 : (List.range' 14464 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval018 : (List.range' 13824 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 13824 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13824) (n₁ := 128) (n₂ := 128) part018_0 part018_1
  have h002 : (List.range' 13824 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13824) (n₁ := 256) (n₂ := 128) h001 part018_2
  have h003 : (List.range' 13824 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13824) (n₁ := 384) (n₂ := 128) h002 part018_3
  have h004 : (List.range' 13824 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13824) (n₁ := 512) (n₂ := 128) h003 part018_4
  have h005 : (List.range' 13824 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13824) (n₁ := 640) (n₂ := 128) h004 part018_5
  exact h005
end Zimin.F42.LabelTables.TailRange
