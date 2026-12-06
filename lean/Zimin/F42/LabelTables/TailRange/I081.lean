import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part081_0 : (List.range' 62208 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part081_1 : (List.range' 62336 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part081_2 : (List.range' 62464 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part081_3 : (List.range' 62592 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part081_4 : (List.range' 62720 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part081_5 : (List.range' 62848 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval081 : (List.range' 62208 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 62208 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62208) (n₁ := 128) (n₂ := 128) part081_0 part081_1
  have h002 : (List.range' 62208 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62208) (n₁ := 256) (n₂ := 128) h001 part081_2
  have h003 : (List.range' 62208 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62208) (n₁ := 384) (n₂ := 128) h002 part081_3
  have h004 : (List.range' 62208 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62208) (n₁ := 512) (n₂ := 128) h003 part081_4
  have h005 : (List.range' 62208 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 62208) (n₁ := 640) (n₂ := 128) h004 part081_5
  exact h005
end Zimin.F42.LabelTables.TailRange
