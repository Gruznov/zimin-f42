import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part025_0 : (List.range' 19200 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part025_1 : (List.range' 19328 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part025_2 : (List.range' 19456 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part025_3 : (List.range' 19584 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part025_4 : (List.range' 19712 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part025_5 : (List.range' 19840 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval025 : (List.range' 19200 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 19200 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19200) (n₁ := 128) (n₂ := 128) part025_0 part025_1
  have h002 : (List.range' 19200 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19200) (n₁ := 256) (n₂ := 128) h001 part025_2
  have h003 : (List.range' 19200 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19200) (n₁ := 384) (n₂ := 128) h002 part025_3
  have h004 : (List.range' 19200 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19200) (n₁ := 512) (n₂ := 128) h003 part025_4
  have h005 : (List.range' 19200 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 19200) (n₁ := 640) (n₂ := 128) h004 part025_5
  exact h005
end Zimin.F42.LabelTables.TailRange
