import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
open Words Z3Full

theorem piece_15499 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_15499.desc 15499 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_15499.desc) (s := 15499) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_15627 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_15627.desc 15627 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_15627.desc) (s := 15627) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_15755 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_15755.desc 15755 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_15755.desc) (s := 15755) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
