import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part010_0 : (List.range' 7680 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part010_1 : (List.range' 7808 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part010_2 : (List.range' 7936 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part010_3 : (List.range' 8064 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part010_4 : (List.range' 8192 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part010_5 : (List.range' 8320 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval010 : (List.range' 7680 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 7680 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 7680) (n₁ := 128) (n₂ := 128) part010_0 part010_1
  have h002 : (List.range' 7680 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 7680) (n₁ := 256) (n₂ := 128) h001 part010_2
  have h003 : (List.range' 7680 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 7680) (n₁ := 384) (n₂ := 128) h002 part010_3
  have h004 : (List.range' 7680 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 7680) (n₁ := 512) (n₂ := 128) h003 part010_4
  have h005 : (List.range' 7680 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 7680) (n₁ := 640) (n₂ := 128) h004 part010_5
  exact h005
end Zimin.F42.LabelTables.TailRange
