import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part031_0 : (List.range' 23808 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part031_1 : (List.range' 23936 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part031_2 : (List.range' 24064 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part031_3 : (List.range' 24192 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part031_4 : (List.range' 24320 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part031_5 : (List.range' 24448 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval031 : (List.range' 23808 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 23808 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23808) (n₁ := 128) (n₂ := 128) part031_0 part031_1
  have h002 : (List.range' 23808 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23808) (n₁ := 256) (n₂ := 128) h001 part031_2
  have h003 : (List.range' 23808 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23808) (n₁ := 384) (n₂ := 128) h002 part031_3
  have h004 : (List.range' 23808 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23808) (n₁ := 512) (n₂ := 128) h003 part031_4
  have h005 : (List.range' 23808 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 23808) (n₁ := 640) (n₂ := 128) h004 part031_5
  exact h005
end Zimin.F42.LabelTables.TailRange
