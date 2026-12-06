import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part026_0 : (List.range' 19968 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part026_1 : (List.range' 20096 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part026_2 : (List.range' 20224 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part026_3 : (List.range' 20352 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part026_4 : (List.range' 20480 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part026_5 : (List.range' 20608 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval026 : (List.range' 19968 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 19968 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19968) (n₁ := 128) (n₂ := 128) part026_0 part026_1
  have h002 : (List.range' 19968 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19968) (n₁ := 256) (n₂ := 128) h001 part026_2
  have h003 : (List.range' 19968 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19968) (n₁ := 384) (n₂ := 128) h002 part026_3
  have h004 : (List.range' 19968 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19968) (n₁ := 512) (n₂ := 128) h003 part026_4
  have h005 : (List.range' 19968 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19968) (n₁ := 640) (n₂ := 128) h004 part026_5
  exact h005
end Zimin.F42.LabelTables.TailRange
