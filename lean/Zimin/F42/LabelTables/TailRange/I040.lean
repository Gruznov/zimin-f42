import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part040_0 : (List.range' 30720 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part040_1 : (List.range' 30848 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part040_2 : (List.range' 30976 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part040_3 : (List.range' 31104 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part040_4 : (List.range' 31232 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part040_5 : (List.range' 31360 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval040 : (List.range' 30720 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 30720 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 30720) (n₁ := 128) (n₂ := 128) part040_0 part040_1
  have h002 : (List.range' 30720 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 30720) (n₁ := 256) (n₂ := 128) h001 part040_2
  have h003 : (List.range' 30720 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 30720) (n₁ := 384) (n₂ := 128) h002 part040_3
  have h004 : (List.range' 30720 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 30720) (n₁ := 512) (n₂ := 128) h003 part040_4
  have h005 : (List.range' 30720 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 30720) (n₁ := 640) (n₂ := 128) h004 part040_5
  exact h005
end Zimin.F42.LabelTables.TailRange
