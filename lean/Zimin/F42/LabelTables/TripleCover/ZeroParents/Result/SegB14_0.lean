import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB14_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0.Pack03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
open Words Z3Full

theorem piece_6395 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_06395.desc 6395 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_06395.desc) (s := 6395) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_6523 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_06523.desc 6523 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_06523.desc) (s := 6523) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_6651 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_06651.desc 6651 52) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_06651.desc) (s := 6651) (n := 52) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB14_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_4219 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_4347 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_4475 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_4603 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_4731 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_4859 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_4987 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_5115 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_5243 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_5371 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_5499 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_5627 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_5755 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_5883 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6011 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6139 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6267 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6395 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6523 hlen) (piece_6651 hlen))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
