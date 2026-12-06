import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part024_0 : (List.range' 18432 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part024_1 : (List.range' 18560 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part024_2 : (List.range' 18688 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part024_3 : (List.range' 18816 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part024_4 : (List.range' 18944 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part024_5 : (List.range' 19072 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval024 : (List.range' 18432 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 18432 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 18432) (n₁ := 128) (n₂ := 128) part024_0 part024_1
  have h002 : (List.range' 18432 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 18432) (n₁ := 256) (n₂ := 128) h001 part024_2
  have h003 : (List.range' 18432 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 18432) (n₁ := 384) (n₂ := 128) h002 part024_3
  have h004 : (List.range' 18432 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 18432) (n₁ := 512) (n₂ := 128) h003 part024_4
  have h005 : (List.range' 18432 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 18432) (n₁ := 640) (n₂ := 128) h004 part024_5
  exact h005
end Zimin.F42.LabelTables.TailRange
