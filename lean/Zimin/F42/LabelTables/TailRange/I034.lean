import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part034_0 : (List.range' 26112 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part034_1 : (List.range' 26240 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part034_2 : (List.range' 26368 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part034_3 : (List.range' 26496 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part034_4 : (List.range' 26624 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part034_5 : (List.range' 26752 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval034 : (List.range' 26112 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 26112 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26112) (n₁ := 128) (n₂ := 128) part034_0 part034_1
  have h002 : (List.range' 26112 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26112) (n₁ := 256) (n₂ := 128) h001 part034_2
  have h003 : (List.range' 26112 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26112) (n₁ := 384) (n₂ := 128) h002 part034_3
  have h004 : (List.range' 26112 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26112) (n₁ := 512) (n₂ := 128) h003 part034_4
  have h005 : (List.range' 26112 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26112) (n₁ := 640) (n₂ := 128) h004 part034_5
  exact h005
end Zimin.F42.LabelTables.TailRange
