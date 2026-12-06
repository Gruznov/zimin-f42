import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part069_0 : (List.range' 52992 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part069_1 : (List.range' 53120 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part069_2 : (List.range' 53248 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part069_3 : (List.range' 53376 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part069_4 : (List.range' 53504 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part069_5 : (List.range' 53632 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval069 : (List.range' 52992 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 52992 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52992) (n₁ := 128) (n₂ := 128) part069_0 part069_1
  have h002 : (List.range' 52992 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52992) (n₁ := 256) (n₂ := 128) h001 part069_2
  have h003 : (List.range' 52992 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52992) (n₁ := 384) (n₂ := 128) h002 part069_3
  have h004 : (List.range' 52992 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52992) (n₁ := 512) (n₂ := 128) h003 part069_4
  have h005 : (List.range' 52992 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 52992) (n₁ := 640) (n₂ := 128) h004 part069_5
  exact h005
end Zimin.F42.LabelTables.TailRange
