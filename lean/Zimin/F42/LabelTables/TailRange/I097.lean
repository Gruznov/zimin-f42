import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part097_0 : (List.range' 74496 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part097_1 : (List.range' 74624 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part097_2 : (List.range' 74752 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part097_3 : (List.range' 74880 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part097_4 : (List.range' 75008 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part097_5 : (List.range' 75136 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval097 : (List.range' 74496 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 74496 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 74496) (n₁ := 128) (n₂ := 128) part097_0 part097_1
  have h002 : (List.range' 74496 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 74496) (n₁ := 256) (n₂ := 128) h001 part097_2
  have h003 : (List.range' 74496 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 74496) (n₁ := 384) (n₂ := 128) h002 part097_3
  have h004 : (List.range' 74496 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 74496) (n₁ := 512) (n₂ := 128) h003 part097_4
  have h005 : (List.range' 74496 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 74496) (n₁ := 640) (n₂ := 128) h004 part097_5
  exact h005
end Zimin.F42.LabelTables.TailRange
