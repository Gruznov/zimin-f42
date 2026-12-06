import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part070_0 : (List.range' 53760 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part070_1 : (List.range' 53888 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part070_2 : (List.range' 54016 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part070_3 : (List.range' 54144 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part070_4 : (List.range' 54272 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part070_5 : (List.range' 54400 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval070 : (List.range' 53760 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 53760 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 53760) (n₁ := 128) (n₂ := 128) part070_0 part070_1
  have h002 : (List.range' 53760 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 53760) (n₁ := 256) (n₂ := 128) h001 part070_2
  have h003 : (List.range' 53760 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 53760) (n₁ := 384) (n₂ := 128) h002 part070_3
  have h004 : (List.range' 53760 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 53760) (n₁ := 512) (n₂ := 128) h003 part070_4
  have h005 : (List.range' 53760 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 53760) (n₁ := 640) (n₂ := 128) h004 part070_5
  exact h005
end Zimin.F42.LabelTables.TailRange
