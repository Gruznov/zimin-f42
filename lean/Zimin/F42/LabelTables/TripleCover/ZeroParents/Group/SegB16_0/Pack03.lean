import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
open Words Z3Full

theorem piece_11415 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11415.desc 11415 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11415.desc) (s := 11415) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_11543 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11543.desc 11543 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11543.desc) (s := 11543) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_11671 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11671.desc 11671 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11671.desc) (s := 11671) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
