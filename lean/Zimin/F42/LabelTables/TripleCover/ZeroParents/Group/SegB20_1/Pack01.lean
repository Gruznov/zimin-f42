import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB20_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
open Words Z3Full

theorem piece_40931 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40931.desc 40931 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_40931.desc) (s := 40931) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_41059 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_41059.desc 41059 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_41059.desc) (s := 41059) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_41187 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_41187.desc 41187 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_41187.desc) (s := 41187) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
