import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1
open Words Z3Full

theorem piece_57115 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57115.desc 57115 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57115.desc) (s := 57115) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57179 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57179.desc 57179 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57179.desc) (s := 57179) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57243 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57243.desc 57243 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57243.desc) (s := 57243) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57307 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57307.desc 57307 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57307.desc) (s := 57307) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57371 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57371.desc 57371 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57371.desc) (s := 57371) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57435 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57435.desc 57435 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57435.desc) (s := 57435) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1
