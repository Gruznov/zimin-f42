import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_22505 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_22505.desc 22505 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_22505.desc) (s := 22505) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_22633 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_22633.desc 22633 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_22633.desc) (s := 22633) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_22761 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_22761.desc 22761 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_22761.desc) (s := 22761) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
