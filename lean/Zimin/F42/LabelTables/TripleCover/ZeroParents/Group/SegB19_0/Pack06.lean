import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_31201 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31201.desc 31201 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31201.desc) (s := 31201) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_31329 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31329.desc 31329 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31329.desc) (s := 31329) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_31457 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31457.desc 31457 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31457.desc) (s := 31457) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
