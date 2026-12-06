import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part014_0 : (List.range' 10752 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part014_1 : (List.range' 10880 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part014_2 : (List.range' 11008 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part014_3 : (List.range' 11136 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part014_4 : (List.range' 11264 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part014_5 : (List.range' 11392 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval014 : (List.range' 10752 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 10752 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 10752) (n₁ := 128) (n₂ := 128) part014_0 part014_1
  have h002 : (List.range' 10752 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 10752) (n₁ := 256) (n₂ := 128) h001 part014_2
  have h003 : (List.range' 10752 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 10752) (n₁ := 384) (n₂ := 128) h002 part014_3
  have h004 : (List.range' 10752 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 10752) (n₁ := 512) (n₂ := 128) h003 part014_4
  have h005 : (List.range' 10752 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 10752) (n₁ := 640) (n₂ := 128) h004 part014_5
  exact h005
end Zimin.F42.LabelTables.TailRange
