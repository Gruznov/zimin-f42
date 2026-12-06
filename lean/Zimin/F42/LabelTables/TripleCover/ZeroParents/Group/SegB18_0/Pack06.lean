import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_23657 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23657.desc 23657 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23657.desc) (s := 23657) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_23785 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23785.desc 23785 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23785.desc) (s := 23785) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_23913 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23913.desc 23913 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23913.desc) (s := 23913) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
