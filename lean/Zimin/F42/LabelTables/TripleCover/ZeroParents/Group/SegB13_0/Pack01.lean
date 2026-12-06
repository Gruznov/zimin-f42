import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB13_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0
open Words Z3Full

theorem piece_2943 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_02943.desc 2943 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_02943.desc) (s := 2943) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_3071 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03071.desc 3071 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03071.desc) (s := 3071) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_3199 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03199.desc 3199 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03199.desc) (s := 3199) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0
