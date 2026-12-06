import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB23_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
open Words Z3Full

theorem piece_63811 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63811.desc 63811 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63811.desc) (s := 63811) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_63875 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63875.desc 63875 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63875.desc) (s := 63875) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_63939 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63939.desc 63939 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63939.desc) (s := 63939) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64003 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64003.desc 64003 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64003.desc) (s := 64003) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64067 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64067.desc 64067 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64067.desc) (s := 64067) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_64131 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64131.desc 64131 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64131.desc) (s := 64131) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
