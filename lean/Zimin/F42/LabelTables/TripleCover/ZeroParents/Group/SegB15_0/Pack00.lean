import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB15_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
open Words Z3Full

theorem piece_6703 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_06703.desc 6703 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_06703.desc) (s := 6703) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_6831 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_06831.desc 6831 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_06831.desc) (s := 6831) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_6959 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_06959.desc 6959 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_06959.desc) (s := 6959) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
