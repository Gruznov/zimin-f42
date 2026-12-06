import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.Glue

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom00 : (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 37411 64).all (domRow rdict triTree) = true := by decide +kernel
theorem dom01 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_37475.desc 37475 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom02 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_37603.desc 37603 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom03 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_37731.desc 37731 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl00 : (List.range' 37411 64).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl01 : (List.range' 37475 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl02 : (List.range' 37603 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl03 : (List.range' 37731 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WBundle.WSegB20_0
