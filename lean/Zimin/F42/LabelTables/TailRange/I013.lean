import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part013_0 : (List.range' 9984 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part013_1 : (List.range' 10112 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part013_2 : (List.range' 10240 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part013_3 : (List.range' 10368 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part013_4 : (List.range' 10496 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part013_5 : (List.range' 10624 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval013 : (List.range' 9984 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 9984 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9984) (n₁ := 128) (n₂ := 128) part013_0 part013_1
  have h002 : (List.range' 9984 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9984) (n₁ := 256) (n₂ := 128) h001 part013_2
  have h003 : (List.range' 9984 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9984) (n₁ := 384) (n₂ := 128) h002 part013_3
  have h004 : (List.range' 9984 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9984) (n₁ := 512) (n₂ := 128) h003 part013_4
  have h005 : (List.range' 9984 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 9984) (n₁ := 640) (n₂ := 128) h004 part013_5
  exact h005
end Zimin.F42.LabelTables.TailRange
