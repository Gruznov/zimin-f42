import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part021_0 : (List.range' 16128 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part021_1 : (List.range' 16256 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part021_2 : (List.range' 16384 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part021_3 : (List.range' 16512 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part021_4 : (List.range' 16640 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part021_5 : (List.range' 16768 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval021 : (List.range' 16128 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 16128 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16128) (n₁ := 128) (n₂ := 128) part021_0 part021_1
  have h002 : (List.range' 16128 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16128) (n₁ := 256) (n₂ := 128) h001 part021_2
  have h003 : (List.range' 16128 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16128) (n₁ := 384) (n₂ := 128) h002 part021_3
  have h004 : (List.range' 16128 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16128) (n₁ := 512) (n₂ := 128) h003 part021_4
  have h005 : (List.range' 16128 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16128) (n₁ := 640) (n₂ := 128) h004 part021_5
  exact h005
end Zimin.F42.LabelTables.TailRange
