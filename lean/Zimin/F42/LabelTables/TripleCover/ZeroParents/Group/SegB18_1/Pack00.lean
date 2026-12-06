import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1
open Words Z3Full

theorem piece_24425 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_24425.desc 24425 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_24425.desc) (s := 24425) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_24553 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_24553.desc 24553 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_24553.desc) (s := 24553) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_24681 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_24681.desc 24681 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_24681.desc) (s := 24681) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1
