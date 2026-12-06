import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB23_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
open Words Z3Full

theorem piece_64579 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64579.desc 64579 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64579.desc) (s := 64579) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64643 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64643.desc 64643 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64643.desc) (s := 64643) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64707 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64707.desc 64707 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64707.desc) (s := 64707) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64771 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64771.desc 64771 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64771.desc) (s := 64771) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64835 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64835.desc 64835 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64835.desc) (s := 64835) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64899 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64899.desc 64899 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64899.desc) (s := 64899) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
