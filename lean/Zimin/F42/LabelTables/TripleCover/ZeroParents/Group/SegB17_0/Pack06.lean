import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
open Words Z3Full

theorem piece_17419 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_17419.desc 17419 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_17419.desc) (s := 17419) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_17547 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_17547.desc 17547 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_17547.desc) (s := 17547) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_17675 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_17675.desc 17675 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_17675.desc) (s := 17675) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
