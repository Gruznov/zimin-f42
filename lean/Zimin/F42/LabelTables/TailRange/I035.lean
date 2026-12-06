import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part035_0 : (List.range' 26880 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part035_1 : (List.range' 27008 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part035_2 : (List.range' 27136 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part035_3 : (List.range' 27264 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part035_4 : (List.range' 27392 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part035_5 : (List.range' 27520 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval035 : (List.range' 26880 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 26880 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26880) (n₁ := 128) (n₂ := 128) part035_0 part035_1
  have h002 : (List.range' 26880 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26880) (n₁ := 256) (n₂ := 128) h001 part035_2
  have h003 : (List.range' 26880 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26880) (n₁ := 384) (n₂ := 128) h002 part035_3
  have h004 : (List.range' 26880 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26880) (n₁ := 512) (n₂ := 128) h003 part035_4
  have h005 : (List.range' 26880 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 26880) (n₁ := 640) (n₂ := 128) h004 part035_5
  exact h005
end Zimin.F42.LabelTables.TailRange
