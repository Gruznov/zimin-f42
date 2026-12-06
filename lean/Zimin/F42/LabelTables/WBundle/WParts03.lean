import Zimin.F42.LabelDictionary.G.SegB20_0
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelTables.Glue

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.WBundle.WSegB20_0
open Z3Full

theorem dom12 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_38883.desc 38883 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom13 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39011.desc 39011 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom14 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39139.desc 39139 128).all (domRow rdict triTree) = true := by decide +kernel
theorem dom15 : (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_39267.desc 39267 128).all (domRow rdict triTree) = true := by decide +kernel
theorem tl12 : (List.range' 38883 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl13 : (List.range' 39011 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl14 : (List.range' 39139 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
theorem tl15 : (List.range' 39267 128).all (fun k => tailRow rdict (wordAt3 k)) = true := by decide +kernel
end Zimin.F42.LabelTables.WBundle.WSegB20_0
