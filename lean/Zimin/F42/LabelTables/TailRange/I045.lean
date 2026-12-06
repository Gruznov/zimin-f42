import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part045_0 : (List.range' 34560 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part045_1 : (List.range' 34688 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part045_2 : (List.range' 34816 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part045_3 : (List.range' 34944 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part045_4 : (List.range' 35072 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part045_5 : (List.range' 35200 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval045 : (List.range' 34560 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 34560 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 34560) (n₁ := 128) (n₂ := 128) part045_0 part045_1
  have h002 : (List.range' 34560 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 34560) (n₁ := 256) (n₂ := 128) h001 part045_2
  have h003 : (List.range' 34560 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 34560) (n₁ := 384) (n₂ := 128) h002 part045_3
  have h004 : (List.range' 34560 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 34560) (n₁ := 512) (n₂ := 128) h003 part045_4
  have h005 : (List.range' 34560 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 34560) (n₁ := 640) (n₂ := 128) h004 part045_5
  exact h005
end Zimin.F42.LabelTables.TailRange
