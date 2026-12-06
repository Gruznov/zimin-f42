import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WFamily.Below
open Z3Full

theorem dom12 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1536 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl12 : (List.range' 1536 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom13 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1664 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl13 : (List.range' 1664 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom14 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1792 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl14 : (List.range' 1792 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom15 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1920 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl15 : (List.range' 1920 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WFamily.Below
