import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part062_0 : (List.range' 47616 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part062_1 : (List.range' 47744 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part062_2 : (List.range' 47872 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part062_3 : (List.range' 48000 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part062_4 : (List.range' 48128 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part062_5 : (List.range' 48256 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval062 : (List.range' 47616 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 47616 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 47616) (n₁ := 128) (n₂ := 128) part062_0 part062_1
  have h002 : (List.range' 47616 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 47616) (n₁ := 256) (n₂ := 128) h001 part062_2
  have h003 : (List.range' 47616 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 47616) (n₁ := 384) (n₂ := 128) h002 part062_3
  have h004 : (List.range' 47616 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 47616) (n₁ := 512) (n₂ := 128) h003 part062_4
  have h005 : (List.range' 47616 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 47616) (n₁ := 640) (n₂ := 128) h004 part062_5
  exact h005
end Zimin.F42.LabelTables.TailRange
