import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
open Words Z3Full

theorem piece_11799 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11799.desc 11799 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11799.desc) (s := 11799) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_11927 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11927.desc 11927 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11927.desc) (s := 11927) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_12055 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12055.desc 12055 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12055.desc) (s := 12055) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
