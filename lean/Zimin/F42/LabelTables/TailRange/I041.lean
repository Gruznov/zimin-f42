import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part041_0 : (List.range' 31488 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part041_1 : (List.range' 31616 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part041_2 : (List.range' 31744 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part041_3 : (List.range' 31872 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part041_4 : (List.range' 32000 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part041_5 : (List.range' 32128 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval041 : (List.range' 31488 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 31488 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 31488) (n₁ := 128) (n₂ := 128) part041_0 part041_1
  have h002 : (List.range' 31488 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 31488) (n₁ := 256) (n₂ := 128) h001 part041_2
  have h003 : (List.range' 31488 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 31488) (n₁ := 384) (n₂ := 128) h002 part041_3
  have h004 : (List.range' 31488 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 31488) (n₁ := 512) (n₂ := 128) h003 part041_4
  have h005 : (List.range' 31488 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 31488) (n₁ := 640) (n₂ := 128) h004 part041_5
  exact h005
end Zimin.F42.LabelTables.TailRange
