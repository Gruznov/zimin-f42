import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part029_0 : (List.range' 22272 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part029_1 : (List.range' 22400 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part029_2 : (List.range' 22528 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part029_3 : (List.range' 22656 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part029_4 : (List.range' 22784 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part029_5 : (List.range' 22912 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval029 : (List.range' 22272 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 22272 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 22272) (n₁ := 128) (n₂ := 128) part029_0 part029_1
  have h002 : (List.range' 22272 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 22272) (n₁ := 256) (n₂ := 128) h001 part029_2
  have h003 : (List.range' 22272 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 22272) (n₁ := 384) (n₂ := 128) h002 part029_3
  have h004 : (List.range' 22272 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 22272) (n₁ := 512) (n₂ := 128) h003 part029_4
  have h005 : (List.range' 22272 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 22272) (n₁ := 640) (n₂ := 128) h004 part029_5
  exact h005
end Zimin.F42.LabelTables.TailRange
