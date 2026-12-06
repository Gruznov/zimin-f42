import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_30817 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30817.desc 30817 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30817.desc) (s := 30817) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_30945 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30945.desc 30945 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30945.desc) (s := 30945) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_31073 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31073.desc 31073 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31073.desc) (s := 31073) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
