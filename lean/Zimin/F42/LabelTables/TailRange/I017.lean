import Zimin.F42.LabelTables.Tables
import Zimin.F42.Z3Full.Rows303

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TailRange
open Words Z3Full

theorem part017_0 : (List.range' 13056 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part017_1 : (List.range' 13184 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part017_2 : (List.range' 13312 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part017_3 : (List.range' 13440 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part017_4 : (List.range' 13568 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem part017_5 : (List.range' 13696 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem interval017 : (List.range' 13056 768).all (fun k => tailRow rdict (wordAt3 k)) = true := by
  have h001 : (List.range' 13056 256).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13056) (n₁ := 128) (n₂ := 128) part017_0 part017_1
  have h002 : (List.range' 13056 384).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13056) (n₁ := 256) (n₂ := 128) h001 part017_2
  have h003 : (List.range' 13056 512).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13056) (n₁ := 384) (n₂ := 128) h002 part017_3
  have h004 : (List.range' 13056 640).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13056) (n₁ := 512) (n₂ := 128) h003 part017_4
  have h005 : (List.range' 13056 768).all (fun k => tailRow rdict (wordAt3 k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => tailRow rdict (wordAt3 k))) (s := 13056) (n₁ := 640) (n₂ := 128) h004 part017_5
  exact h005
end Zimin.F42.LabelTables.TailRange
