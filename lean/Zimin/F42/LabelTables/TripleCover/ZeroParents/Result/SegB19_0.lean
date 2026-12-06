import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.Pack03
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.Pack04
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.Pack05
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0.Pack06

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
open Words Z3Full

theorem piece_31585 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31585.desc 31585 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31585.desc) (s := 31585) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_31713 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31713.desc 31713 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31713.desc) (s := 31713) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_31841 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_31841.desc 31841 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_31841.desc) (s := 31841) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB19_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_28897 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29025 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29153 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29281 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29409 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29537 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29665 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29793 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_29921 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30049 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30177 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30305 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30433 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30561 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30689 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30817 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_30945 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_31073 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_31201 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_31329 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_31457 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_31585 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_31713 hlen) (piece_31841 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_0
