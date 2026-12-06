import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WFamily.Below
open Z3Full

theorem dom04 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 512 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl04 : (List.range' 512 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom05 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 640 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl05 : (List.range' 640 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom06 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 768 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl06 : (List.range' 768 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom07 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 896 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl07 : (List.range' 896 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WFamily.Below
