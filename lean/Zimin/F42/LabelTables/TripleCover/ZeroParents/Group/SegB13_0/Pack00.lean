import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB13_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0
open Words Z3Full

theorem piece_2559 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_02559.desc 2559 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_02559.desc) (s := 2559) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_2687 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_02687.desc 2687 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_02687.desc) (s := 2687) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_2815 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_02815.desc 2815 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_02815.desc) (s := 2815) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0
