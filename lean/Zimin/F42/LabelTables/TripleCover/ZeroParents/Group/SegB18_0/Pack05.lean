import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_23273 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23273.desc 23273 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23273.desc) (s := 23273) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_23401 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23401.desc 23401 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23401.desc) (s := 23401) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_23529 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_23529.desc 23529 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_23529.desc) (s := 23529) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
