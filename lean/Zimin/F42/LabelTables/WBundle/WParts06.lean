import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.Glue

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom24 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40419.desc 40419 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl24 : (List.range' 40419 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WBundle.WSegB20_0
