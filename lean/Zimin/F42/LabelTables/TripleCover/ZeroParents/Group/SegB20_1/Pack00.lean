import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB20_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
open Words Z3Full

theorem piece_40547 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40547.desc 40547 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_40547.desc) (s := 40547) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_40675 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40675.desc 40675 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_40675.desc) (s := 40675) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_40803 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_40803.desc 40803 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_40803.desc) (s := 40803) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
