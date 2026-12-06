import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB24_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_2.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_2.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_2
open Words Z3Full

theorem piece_72315 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_72315.desc 72315 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_72315.desc) (s := 72315) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_72379 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_72379.desc 72379 12) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_72379.desc) (s := 72379) (n := 12) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB24_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71291 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71355 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71419 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71483 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71547 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71611 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71675 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71739 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71803 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71867 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71931 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_71995 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_72059 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_72123 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_72187 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_72251 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_72315 hlen) (piece_72379 hlen))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_2
