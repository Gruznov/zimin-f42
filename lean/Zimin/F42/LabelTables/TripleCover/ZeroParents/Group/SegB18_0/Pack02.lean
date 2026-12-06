import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_22121 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_22121.desc 22121 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_22121.desc) (s := 22121) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_22249 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_22249.desc 22249 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_22249.desc) (s := 22249) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_22377 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_22377.desc 22377 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_22377.desc) (s := 22377) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
