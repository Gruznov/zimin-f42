import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part089_0 : (List.range' 68352 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part089_1 : (List.range' 68480 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part089_2 : (List.range' 68608 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part089_3 : (List.range' 68736 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part089_4 : (List.range' 68864 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part089_5 : (List.range' 68992 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval089 : (List.range' 68352 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 68352 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 68352) (n₁ := 128) (n₂ := 128) part089_0 part089_1
  have h002 : (List.range' 68352 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 68352) (n₁ := 256) (n₂ := 128) h001 part089_2
  have h003 : (List.range' 68352 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 68352) (n₁ := 384) (n₂ := 128) h002 part089_3
  have h004 : (List.range' 68352 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 68352) (n₁ := 512) (n₂ := 128) h003 part089_4
  have h005 : (List.range' 68352 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 68352) (n₁ := 640) (n₂ := 128) h004 part089_5
  exact h005
end Zimin.F42.LabelTables.TailRange
