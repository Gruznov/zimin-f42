import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB23_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
open Words Z3Full

theorem piece_64195 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64195.desc 64195 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64195.desc) (s := 64195) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64259 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64259.desc 64259 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64259.desc) (s := 64259) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64323 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64323.desc 64323 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64323.desc) (s := 64323) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64387 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64387.desc 64387 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64387.desc) (s := 64387) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64451 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64451.desc 64451 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64451.desc) (s := 64451) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64515 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64515.desc 64515 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64515.desc) (s := 64515) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
