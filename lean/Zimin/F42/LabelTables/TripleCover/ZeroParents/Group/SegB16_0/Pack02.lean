import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
open Words Z3Full

theorem piece_11031 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11031.desc 11031 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11031.desc) (s := 11031) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_11159 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11159.desc 11159 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11159.desc) (s := 11159) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_11287 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_11287.desc 11287 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_11287.desc) (s := 11287) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
