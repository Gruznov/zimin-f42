import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_2.Pack00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_2
open Words Z3Full

theorem piece_28521 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_28521.desc 28521 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_28521.desc) (s := 28521) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_28649 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_28649.desc 28649 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_28649.desc) (s := 28649) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_28777 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_28777.desc 28777 120) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_28777.desc) (s := 28777) (n := 120) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB18_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_27497 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_27625 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_27753 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_27881 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_28009 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_28137 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_28265 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_28393 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_28521 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_28649 hlen) (piece_28777 hlen)))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_2
