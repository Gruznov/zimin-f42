import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
open Words Z3Full

theorem piece_32737 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32737.desc 32737 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32737.desc) (s := 32737) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_32865 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32865.desc 32865 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32865.desc) (s := 32865) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_32993 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_32993.desc 32993 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_32993.desc) (s := 32993) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
