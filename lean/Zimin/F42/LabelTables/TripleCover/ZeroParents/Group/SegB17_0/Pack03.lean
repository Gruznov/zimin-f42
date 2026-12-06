import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
open Words Z3Full

theorem piece_16267 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16267.desc 16267 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16267.desc) (s := 16267) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_16395 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16395.desc 16395 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16395.desc) (s := 16395) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_16523 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16523.desc 16523 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16523.desc) (s := 16523) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
