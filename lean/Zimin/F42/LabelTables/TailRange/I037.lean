import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part037_0 : (List.range' 28416 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part037_1 : (List.range' 28544 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part037_2 : (List.range' 28672 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part037_3 : (List.range' 28800 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part037_4 : (List.range' 28928 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part037_5 : (List.range' 29056 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval037 : (List.range' 28416 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 28416 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 28416) (n₁ := 128) (n₂ := 128) part037_0 part037_1
  have h002 : (List.range' 28416 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 28416) (n₁ := 256) (n₂ := 128) h001 part037_2
  have h003 : (List.range' 28416 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 28416) (n₁ := 384) (n₂ := 128) h002 part037_3
  have h004 : (List.range' 28416 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 28416) (n₁ := 512) (n₂ := 128) h003 part037_4
  have h005 : (List.range' 28416 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 28416) (n₁ := 640) (n₂ := 128) h004 part037_5
  exact h005
end Zimin.F42.LabelTables.TailRange
