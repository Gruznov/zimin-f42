import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
open Words Z3Full

theorem piece_10263 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 10263 128) :=
  checked_zero_piece (d := LabelDictionary.br3N) (s := 10263) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_10391 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_10391.desc 10391 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_10391.desc) (s := 10391) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_10519 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_10519.desc 10519 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_10519.desc) (s := 10519) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
