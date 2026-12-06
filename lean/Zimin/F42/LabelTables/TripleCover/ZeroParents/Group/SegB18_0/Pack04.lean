import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_22889 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_22889.desc 22889 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_22889.desc) (s := 22889) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_23017 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23017.desc 23017 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23017.desc) (s := 23017) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_23145 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23145.desc 23145 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23145.desc) (s := 23145) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
