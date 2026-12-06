import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WFamily.Below
open Z3Full

theorem dom08 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1024 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl08 : (List.range' 1024 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom09 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1152 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl09 : (List.range' 1152 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom10 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1280 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl10 : (List.range' 1280 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom11 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 1408 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl11 : (List.range' 1408 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WFamily.Below
