import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part003_0 : (List.range' 2304 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part003_1 : (List.range' 2432 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part003_2 : (List.range' 2560 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part003_3 : (List.range' 2688 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part003_4 : (List.range' 2816 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part003_5 : (List.range' 2944 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval003 : (List.range' 2304 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 2304 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2304) (n₁ := 128) (n₂ := 128) part003_0 part003_1
  have h002 : (List.range' 2304 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2304) (n₁ := 256) (n₂ := 128) h001 part003_2
  have h003 : (List.range' 2304 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2304) (n₁ := 384) (n₂ := 128) h002 part003_3
  have h004 : (List.range' 2304 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2304) (n₁ := 512) (n₂ := 128) h003 part003_4
  have h005 : (List.range' 2304 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 2304) (n₁ := 640) (n₂ := 128) h004 part003_5
  exact h005
end Zimin.F42.LabelTables.TailRange
