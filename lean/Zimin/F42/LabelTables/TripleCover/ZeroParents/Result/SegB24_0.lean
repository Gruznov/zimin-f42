import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB24_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0.Pack03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0
open Words Z3Full

theorem piece_69691 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_69691.desc 69691 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_69691.desc) (s := 69691) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB24_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68187 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68219 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68283 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68347 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68411 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68475 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68539 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68603 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68667 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68731 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68795 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68859 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68923 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68987 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69051 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69115 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69179 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69243 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69307 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69371 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69435 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69499 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69563 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69627 hlen) (piece_69691 hlen)))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0
