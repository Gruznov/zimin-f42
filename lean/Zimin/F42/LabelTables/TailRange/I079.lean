import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part079_0 : (List.range' 60672 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part079_1 : (List.range' 60800 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part079_2 : (List.range' 60928 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part079_3 : (List.range' 61056 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part079_4 : (List.range' 61184 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part079_5 : (List.range' 61312 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval079 : (List.range' 60672 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 60672 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 60672) (n₁ := 128) (n₂ := 128) part079_0 part079_1
  have h002 : (List.range' 60672 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 60672) (n₁ := 256) (n₂ := 128) h001 part079_2
  have h003 : (List.range' 60672 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 60672) (n₁ := 384) (n₂ := 128) h002 part079_3
  have h004 : (List.range' 60672 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 60672) (n₁ := 512) (n₂ := 128) h003 part079_4
  have h005 : (List.range' 60672 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 60672) (n₁ := 640) (n₂ := 128) h004 part079_5
  exact h005
end Zimin.F42.LabelTables.TailRange
