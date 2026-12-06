import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_30433 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30433.desc 30433 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30433.desc) (s := 30433) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_30561 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30561.desc 30561 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30561.desc) (s := 30561) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_30689 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30689.desc 30689 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30689.desc) (s := 30689) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
