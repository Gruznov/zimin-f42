import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB23_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_3.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_3.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_3
open Words Z3Full

theorem piece_67907 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_67907.desc 67907 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_67907.desc) (s := 67907) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_67971 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_67971.desc 67971 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_67971.desc) (s := 67971) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_68035 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_68035.desc 68035 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_68035.desc) (s := 68035) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_68099 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_68099.desc 68099 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_68099.desc) (s := 68099) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_68163 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_68163.desc 68163 24) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_68163.desc) (s := 68163) (n := 24) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB23_3.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66883 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66947 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67011 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67075 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67139 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67203 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67267 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67331 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67395 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67459 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67523 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67587 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67651 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67715 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67779 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67843 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67907 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_67971 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68035 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_68099 hlen) (piece_68163 hlen)))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_3
