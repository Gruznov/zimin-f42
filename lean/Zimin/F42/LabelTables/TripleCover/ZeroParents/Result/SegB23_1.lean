import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB23_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
open Words Z3Full

theorem piece_64963 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_64963.desc 64963 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_64963.desc) (s := 64963) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_65027 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_65027.desc 65027 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_65027.desc) (s := 65027) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_65091 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_65091.desc 65091 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_65091.desc) (s := 65091) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_65155 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_65155.desc 65155 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_65155.desc) (s := 65155) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_65219 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_65219.desc 65219 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_65219.desc) (s := 65219) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_65283 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_65283.desc 65283 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_65283.desc) (s := 65283) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB23_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63811 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63875 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63939 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64003 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64067 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64131 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64195 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64259 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64323 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64387 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64451 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64515 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64579 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64643 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64707 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64771 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64835 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64899 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_64963 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65027 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65091 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65155 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65219 hlen) (piece_65283 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_1
