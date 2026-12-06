import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_0.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_0
open Words Z3Full

theorem piece_55963 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_55963.desc 55963 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_55963.desc) (s := 55963) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_56027 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_56027.desc 56027 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_56027.desc) (s := 56027) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_56091 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_56091.desc 56091 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_56091.desc) (s := 56091) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_56155 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_56155.desc 56155 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_56155.desc) (s := 56155) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_56219 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_56219.desc 56219 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_56219.desc) (s := 56219) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_56283 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_56283.desc 56283 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_56283.desc) (s := 56283) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB22_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54811 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54875 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54939 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55003 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55067 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55131 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55195 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55259 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55323 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55387 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55451 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55515 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55579 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55643 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55707 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55771 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55835 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55899 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_55963 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56027 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56091 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56155 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56219 hlen) (piece_56283 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_0
