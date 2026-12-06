import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
open Words Z3Full

theorem piece_15883 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_15883.desc 15883 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_15883.desc) (s := 15883) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_16011 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16011.desc 16011 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16011.desc) (s := 16011) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_16139 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16139.desc 16139 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16139.desc) (s := 16139) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
