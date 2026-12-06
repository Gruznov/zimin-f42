import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB15_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
open Words Z3Full

theorem piece_7471 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07471.desc 7471 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07471.desc) (s := 7471) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_7599 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07599.desc 7599 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07599.desc) (s := 7599) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_7727 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07727.desc 7727 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07727.desc) (s := 7727) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
