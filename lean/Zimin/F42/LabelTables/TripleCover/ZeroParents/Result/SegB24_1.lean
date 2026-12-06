import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB24_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_1.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_1.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_1
open Words Z3Full

theorem piece_71163 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_71163.desc 71163 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_71163.desc) (s := 71163) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_71227 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_71227.desc 71227 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_71227.desc) (s := 71227) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB24_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69755 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69819 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69883 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_69947 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70011 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70075 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70139 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70203 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70267 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70331 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70395 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70459 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70523 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70587 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70651 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70715 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70779 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70843 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70907 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_70971 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71035 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71099 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71163 hlen) (piece_71227 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_1
