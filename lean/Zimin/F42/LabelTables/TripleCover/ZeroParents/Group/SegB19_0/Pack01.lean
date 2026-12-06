import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_29281 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29281.desc 29281 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29281.desc) (s := 29281) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_29409 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29409.desc 29409 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29409.desc) (s := 29409) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_29537 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29537.desc 29537 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29537.desc) (s := 29537) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
