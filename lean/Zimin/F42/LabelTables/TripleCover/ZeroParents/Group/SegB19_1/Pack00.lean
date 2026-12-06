import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
open Words Z3Full

theorem piece_31969 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31969.desc 31969 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31969.desc) (s := 31969) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_32097 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32097.desc 32097 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32097.desc) (s := 32097) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_32225 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32225.desc 32225 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32225.desc) (s := 32225) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
