import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part051_0 : (List.range' 39168 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part051_1 : (List.range' 39296 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part051_2 : (List.range' 39424 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part051_3 : (List.range' 39552 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part051_4 : (List.range' 39680 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part051_5 : (List.range' 39808 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval051 : (List.range' 39168 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 39168 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39168) (n₁ := 128) (n₂ := 128) part051_0 part051_1
  have h002 : (List.range' 39168 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39168) (n₁ := 256) (n₂ := 128) h001 part051_2
  have h003 : (List.range' 39168 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39168) (n₁ := 384) (n₂ := 128) h002 part051_3
  have h004 : (List.range' 39168 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39168) (n₁ := 512) (n₂ := 128) h003 part051_4
  have h005 : (List.range' 39168 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 39168) (n₁ := 640) (n₂ := 128) h004 part051_5
  exact h005
end Zimin.F42.LabelTables.TailRange
