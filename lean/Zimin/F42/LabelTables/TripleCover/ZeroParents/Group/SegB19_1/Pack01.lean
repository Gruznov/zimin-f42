import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
open Words Z3Full

theorem piece_32353 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32353.desc 32353 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32353.desc) (s := 32353) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_32481 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32481.desc 32481 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32481.desc) (s := 32481) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_32609 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32609.desc 32609 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32609.desc) (s := 32609) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
