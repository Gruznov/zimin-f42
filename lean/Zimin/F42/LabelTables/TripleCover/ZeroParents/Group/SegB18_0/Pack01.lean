import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_21737 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_21737.desc 21737 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_21737.desc) (s := 21737) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_21865 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_21865.desc 21865 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_21865.desc) (s := 21865) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_21993 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_21993.desc 21993 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_21993.desc) (s := 21993) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
