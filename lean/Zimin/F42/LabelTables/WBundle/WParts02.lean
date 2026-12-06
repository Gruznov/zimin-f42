import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.Glue

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom08 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_38371.desc 38371 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom09 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_38499.desc 38499 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom10 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_38627.desc 38627 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom11 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_38755.desc 38755 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl08 : (List.range' 38371 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl09 : (List.range' 38499 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl10 : (List.range' 38627 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl11 : (List.range' 38755 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WBundle.WSegB20_0
