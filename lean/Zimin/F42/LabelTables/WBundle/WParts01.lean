import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.Glue

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom04 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_37859.desc 37859 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom05 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_37987.desc 37987 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom06 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_38115.desc 38115 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom07 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_38243.desc 38243 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl04 : (List.range' 37859 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl05 : (List.range' 37987 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl06 : (List.range' 38115 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl07 : (List.range' 38243 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WBundle.WSegB20_0
