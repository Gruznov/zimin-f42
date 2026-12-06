import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part073_0 : (List.range' 56064 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part073_1 : (List.range' 56192 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part073_2 : (List.range' 56320 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part073_3 : (List.range' 56448 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part073_4 : (List.range' 56576 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part073_5 : (List.range' 56704 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval073 : (List.range' 56064 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 56064 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 56064) (n₁ := 128) (n₂ := 128) part073_0 part073_1
  have h002 : (List.range' 56064 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 56064) (n₁ := 256) (n₂ := 128) h001 part073_2
  have h003 : (List.range' 56064 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 56064) (n₁ := 384) (n₂ := 128) h002 part073_3
  have h004 : (List.range' 56064 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 56064) (n₁ := 512) (n₂ := 128) h003 part073_4
  have h005 : (List.range' 56064 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 56064) (n₁ := 640) (n₂ := 128) h004 part073_5
  exact h005
end Zimin.F42.LabelTables.TailRange
