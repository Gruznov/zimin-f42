import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_30049 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30049.desc 30049 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30049.desc) (s := 30049) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_30177 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30177.desc 30177 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30177.desc) (s := 30177) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_30305 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_30305.desc 30305 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_30305.desc) (s := 30305) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
