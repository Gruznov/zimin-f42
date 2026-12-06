import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB14_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
open Words Z3Full

theorem piece_4987 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_04987.desc 4987 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_04987.desc) (s := 4987) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_5115 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_05115.desc 5115 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_05115.desc) (s := 5115) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_5243 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_05243.desc 5243 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_05243.desc) (s := 5243) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
