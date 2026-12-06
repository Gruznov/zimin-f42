import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part022_0 : (List.range' 16896 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part022_1 : (List.range' 17024 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part022_2 : (List.range' 17152 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part022_3 : (List.range' 17280 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part022_4 : (List.range' 17408 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part022_5 : (List.range' 17536 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval022 : (List.range' 16896 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 16896 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16896) (n₁ := 128) (n₂ := 128) part022_0 part022_1
  have h002 : (List.range' 16896 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16896) (n₁ := 256) (n₂ := 128) h001 part022_2
  have h003 : (List.range' 16896 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16896) (n₁ := 384) (n₂ := 128) h002 part022_3
  have h004 : (List.range' 16896 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16896) (n₁ := 512) (n₂ := 128) h003 part022_4
  have h005 : (List.range' 16896 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 16896) (n₁ := 640) (n₂ := 128) h004 part022_5
  exact h005
end Zimin.F42.LabelTables.TailRange
