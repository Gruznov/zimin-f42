import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.Below
import Zimin.F42.LabelTables.GRange.BelowParts00
import Zimin.F42.LabelTables.GRange.BelowParts01
import Zimin.F42.LabelTables.GRange.BelowParts02
import Zimin.F42.LabelTables.GRange.BelowParts03
import Zimin.F42.LabelTables.GRange.BelowParts04

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.Below
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.Below.segEntries.all (gRow rdict) = true := by
  apply fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 0) (n := 2559) hlen (by decide)
  have h1 : (List.range' 0 1024).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 0) (n₁ := 512) (n₂ := 512) range0 range1
  have h2 : (List.range' 0 1536).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 0) (n₁ := 1024) (n₂ := 512) h1 range2
  have h3 : (List.range' 0 2048).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 0) (n₁ := 1536) (n₂ := 512) h2 range3
  have h4 : (List.range' 0 2559).all (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k)) = true :=
    LabelDictionary.all_range_split (f := (fun k => pairOK rdict (lenOf3 k) (LabelDictionary.br3N k))) (s := 0) (n₁ := 2048) (n₂ := 511) h3 range4
  exact h4
end Zimin.F42.LabelTables.GRange.Below
