import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part087_0 : (List.range' 66816 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part087_1 : (List.range' 66944 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part087_2 : (List.range' 67072 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part087_3 : (List.range' 67200 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part087_4 : (List.range' 67328 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part087_5 : (List.range' 67456 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval087 : (List.range' 66816 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 66816 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66816) (n₁ := 128) (n₂ := 128) part087_0 part087_1
  have h002 : (List.range' 66816 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66816) (n₁ := 256) (n₂ := 128) h001 part087_2
  have h003 : (List.range' 66816 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66816) (n₁ := 384) (n₂ := 128) h002 part087_3
  have h004 : (List.range' 66816 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66816) (n₁ := 512) (n₂ := 128) h003 part087_4
  have h005 : (List.range' 66816 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 66816) (n₁ := 640) (n₂ := 128) h004 part087_5
  exact h005
end Zimin.F42.LabelTables.TailRange
