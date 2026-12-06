import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB27_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB27_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB27_0.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB27_0
open Words Z3Full

theorem piece_76981 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B26_76981.desc 76981 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B26_76981.desc) (s := 76981) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_77013 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B26_77013.desc 77013 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B26_77013.desc) (s := 77013) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_77045 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B26_77045.desc 77045 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B26_77045.desc) (s := 77045) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_77077 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B26_77077.desc 77077 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B26_77077.desc) (s := 77077) (n := 32) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB27_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76469 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76501 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76533 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76565 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76597 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76629 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76661 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76693 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76725 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76757 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76789 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76821 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76853 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76885 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76917 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76949 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76981 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77013 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77045 hlen) (piece_77077 hlen))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB27_0
