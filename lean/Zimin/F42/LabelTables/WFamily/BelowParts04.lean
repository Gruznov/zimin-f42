import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WFamily.Below
open Z3Full

theorem dom16 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 2048 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl16 : (List.range' 2048 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom17 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 2176 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl17 : (List.range' 2176 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom18 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 2304 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl18 : (List.range' 2304 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom19 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 2432 127).all (domRow rdict triTree) = true := by decide +kernel
theorem tl19 : (List.range' 2432 127).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WFamily.Below
