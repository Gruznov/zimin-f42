import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_21353 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_21353.desc 21353 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_21353.desc) (s := 21353) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_21481 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_21481.desc 21481 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_21481.desc) (s := 21481) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_21609 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_21609.desc 21609 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_21609.desc) (s := 21609) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
