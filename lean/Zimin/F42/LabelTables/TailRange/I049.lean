import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part049_0 : (List.range' 37632 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part049_1 : (List.range' 37760 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part049_2 : (List.range' 37888 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part049_3 : (List.range' 38016 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part049_4 : (List.range' 38144 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part049_5 : (List.range' 38272 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval049 : (List.range' 37632 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 37632 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 37632) (n₁ := 128) (n₂ := 128) part049_0 part049_1
  have h002 : (List.range' 37632 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 37632) (n₁ := 256) (n₂ := 128) h001 part049_2
  have h003 : (List.range' 37632 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 37632) (n₁ := 384) (n₂ := 128) h002 part049_3
  have h004 : (List.range' 37632 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 37632) (n₁ := 512) (n₂ := 128) h003 part049_4
  have h005 : (List.range' 37632 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 37632) (n₁ := 640) (n₂ := 128) h004 part049_5
  exact h005
end Zimin.F42.LabelTables.TailRange
