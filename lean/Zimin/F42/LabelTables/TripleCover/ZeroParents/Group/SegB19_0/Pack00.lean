import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_28897 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_28897.desc 28897 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_28897.desc) (s := 28897) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_29025 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29025.desc 29025 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29025.desc) (s := 29025) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_29153 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29153.desc 29153 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29153.desc) (s := 29153) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
