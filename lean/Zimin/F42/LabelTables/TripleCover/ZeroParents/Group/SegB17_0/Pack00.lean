import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
open Words Z3Full

theorem piece_15115 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_15115.desc 15115 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_15115.desc) (s := 15115) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_15243 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_15243.desc 15243 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_15243.desc) (s := 15243) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_15371 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_15371.desc 15371 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_15371.desc) (s := 15371) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
