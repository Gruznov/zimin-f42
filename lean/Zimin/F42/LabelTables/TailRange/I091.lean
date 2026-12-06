import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part091_0 : (List.range' 69888 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part091_1 : (List.range' 70016 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part091_2 : (List.range' 70144 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part091_3 : (List.range' 70272 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part091_4 : (List.range' 70400 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part091_5 : (List.range' 70528 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval091 : (List.range' 69888 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 69888 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69888) (n₁ := 128) (n₂ := 128) part091_0 part091_1
  have h002 : (List.range' 69888 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69888) (n₁ := 256) (n₂ := 128) h001 part091_2
  have h003 : (List.range' 69888 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69888) (n₁ := 384) (n₂ := 128) h002 part091_3
  have h004 : (List.range' 69888 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69888) (n₁ := 512) (n₂ := 128) h003 part091_4
  have h005 : (List.range' 69888 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 69888) (n₁ := 640) (n₂ := 128) h004 part091_5
  exact h005
end Zimin.F42.LabelTables.TailRange
