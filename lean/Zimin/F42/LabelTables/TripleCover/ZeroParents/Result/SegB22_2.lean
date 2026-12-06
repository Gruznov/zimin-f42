import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2
open Words Z3Full

theorem piece_59291 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_59291.desc 59291 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_59291.desc) (s := 59291) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_59355 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_59355.desc 59355 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_59355.desc) (s := 59355) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB22_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57883 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57947 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58011 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58075 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58139 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58203 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58267 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58331 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58395 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58459 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58523 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58587 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58651 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58715 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58779 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58843 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58907 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_58971 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59035 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59099 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59163 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59227 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59291 hlen) (piece_59355 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2
