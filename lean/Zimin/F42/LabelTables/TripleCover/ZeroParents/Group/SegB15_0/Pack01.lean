import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB15_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
open Words Z3Full

theorem piece_7087 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07087.desc 7087 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07087.desc) (s := 7087) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_7215 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07215.desc 7215 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07215.desc) (s := 7215) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_7343 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07343.desc 7343 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07343.desc) (s := 7343) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
