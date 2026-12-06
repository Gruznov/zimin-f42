import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
open Words Z3Full

theorem piece_12183 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12183.desc 12183 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12183.desc) (s := 12183) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_12311 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12311.desc 12311 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12311.desc) (s := 12311) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_12439 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12439.desc 12439 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12439.desc) (s := 12439) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
