import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part100_0 : (List.range' 76800 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part100_1 : (List.range' 76928 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part100_2 : (List.range' 77056 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part100_3 : (List.range' 77184 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part100_4 : (List.range' 77312 69).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval100 : (List.range' 76800 581).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 76800 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76800) (n₁ := 128) (n₂ := 128) part100_0 part100_1
  have h002 : (List.range' 76800 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76800) (n₁ := 256) (n₂ := 128) h001 part100_2
  have h003 : (List.range' 76800 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76800) (n₁ := 384) (n₂ := 128) h002 part100_3
  have h004 : (List.range' 76800 581).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76800) (n₁ := 512) (n₂ := 69) h003 part100_4
  exact h004
end Zimin.F42.LabelTables.TailRange
