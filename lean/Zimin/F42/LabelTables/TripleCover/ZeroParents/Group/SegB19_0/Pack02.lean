import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_29665 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29665.desc 29665 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29665.desc) (s := 29665) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_29793 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29793.desc 29793 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29793.desc) (s := 29793) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_29921 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_29921.desc 29921 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_29921.desc) (s := 29921) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
