import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB15_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_1
open Words Z3Full

theorem piece_9775 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_09775.desc 9775 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_09775.desc) (s := 9775) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_9903 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_09903.desc 9903 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_09903.desc) (s := 9903) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_10031 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_10031.desc 10031 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_10031.desc) (s := 10031) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_10159 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_10159.desc 10159 104) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_10159.desc) (s := 10159) (n := 104) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB15_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_9775 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_9903 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_10031 hlen) (piece_10159 hlen))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_1
