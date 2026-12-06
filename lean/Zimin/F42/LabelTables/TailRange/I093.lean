import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part093_0 : (List.range' 71424 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part093_1 : (List.range' 71552 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part093_2 : (List.range' 71680 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part093_3 : (List.range' 71808 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part093_4 : (List.range' 71936 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part093_5 : (List.range' 72064 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval093 : (List.range' 71424 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 71424 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 71424) (n₁ := 128) (n₂ := 128) part093_0 part093_1
  have h002 : (List.range' 71424 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 71424) (n₁ := 256) (n₂ := 128) h001 part093_2
  have h003 : (List.range' 71424 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 71424) (n₁ := 384) (n₂ := 128) h002 part093_3
  have h004 : (List.range' 71424 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 71424) (n₁ := 512) (n₂ := 128) h003 part093_4
  have h005 : (List.range' 71424 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 71424) (n₁ := 640) (n₂ := 128) h004 part093_5
  exact h005
end Zimin.F42.LabelTables.TailRange
