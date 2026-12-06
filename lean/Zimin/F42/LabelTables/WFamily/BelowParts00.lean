import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.Bridge

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WFamily.Below
open Z3Full

theorem dom00 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 0 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl00 : (List.range' 0 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom01 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 128 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl01 : (List.range' 128 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom02 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 256 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl02 : (List.range' 256 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem dom03 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 384 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl03 : (List.range' 384 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WFamily.Below
