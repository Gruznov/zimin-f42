import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part099_0 : (List.range' 76032 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part099_1 : (List.range' 76160 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part099_2 : (List.range' 76288 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part099_3 : (List.range' 76416 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part099_4 : (List.range' 76544 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part099_5 : (List.range' 76672 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval099 : (List.range' 76032 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 76032 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76032) (n₁ := 128) (n₂ := 128) part099_0 part099_1
  have h002 : (List.range' 76032 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76032) (n₁ := 256) (n₂ := 128) h001 part099_2
  have h003 : (List.range' 76032 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76032) (n₁ := 384) (n₂ := 128) h002 part099_3
  have h004 : (List.range' 76032 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76032) (n₁ := 512) (n₂ := 128) h003 part099_4
  have h005 : (List.range' 76032 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 76032) (n₁ := 640) (n₂ := 128) h004 part099_5
  exact h005
end Zimin.F42.LabelTables.TailRange
