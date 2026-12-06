import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.Glue

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom20 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39907.desc 39907 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom21 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40035.desc 40035 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom22 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40163.desc 40163 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom23 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40291.desc 40291 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl20 : (List.range' 39907 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl21 : (List.range' 40035 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl22 : (List.range' 40163 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl23 : (List.range' 40291 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WBundle.WSegB20_0
