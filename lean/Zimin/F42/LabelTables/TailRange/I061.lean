import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part061_0 : (List.range' 46848 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part061_1 : (List.range' 46976 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part061_2 : (List.range' 47104 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part061_3 : (List.range' 47232 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part061_4 : (List.range' 47360 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part061_5 : (List.range' 47488 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval061 : (List.range' 46848 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 46848 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46848) (n₁ := 128) (n₂ := 128) part061_0 part061_1
  have h002 : (List.range' 46848 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46848) (n₁ := 256) (n₂ := 128) h001 part061_2
  have h003 : (List.range' 46848 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46848) (n₁ := 384) (n₂ := 128) h002 part061_3
  have h004 : (List.range' 46848 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46848) (n₁ := 512) (n₂ := 128) h003 part061_4
  have h005 : (List.range' 46848 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 46848) (n₁ := 640) (n₂ := 128) h004 part061_5
  exact h005
end Zimin.F42.LabelTables.TailRange
