import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB14_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
open Words Z3Full

theorem piece_4219 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_04219.desc 4219 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_04219.desc) (s := 4219) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_4347 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_04347.desc 4347 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_04347.desc) (s := 4347) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_4475 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_04475.desc 4475 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_04475.desc) (s := 4475) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
