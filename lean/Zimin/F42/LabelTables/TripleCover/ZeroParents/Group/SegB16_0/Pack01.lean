import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
open Words Z3Full

theorem piece_10647 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_10647.desc 10647 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_10647.desc) (s := 10647) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_10775 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_10775.desc 10775 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_10775.desc) (s := 10775) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_10903 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_10903.desc 10903 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_10903.desc) (s := 10903) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
