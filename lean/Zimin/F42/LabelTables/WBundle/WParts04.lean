import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.Glue

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom16 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39395.desc 39395 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom17 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39523.desc 39523 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom18 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39651.desc 39651 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom19 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39779.desc 39779 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl16 : (List.range' 39395 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl17 : (List.range' 39523 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl18 : (List.range' 39651 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl19 : (List.range' 39779 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WBundle.WSegB20_0
