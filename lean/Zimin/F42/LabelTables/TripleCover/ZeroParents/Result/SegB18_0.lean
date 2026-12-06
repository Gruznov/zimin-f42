import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.Pack03
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.Pack04
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.Pack05
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0.Pack06

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
open Words Z3Full

theorem piece_24041 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_24041.desc 24041 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_24041.desc) (s := 24041) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_24169 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_24169.desc 24169 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_24169.desc) (s := 24169) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_24297 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_24297.desc 24297 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_24297.desc) (s := 24297) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB18_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_21353 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_21481 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_21609 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_21737 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_21865 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_21993 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_22121 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_22249 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_22377 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_22505 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_22633 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_22761 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_22889 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23017 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23145 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23273 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23401 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23529 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23657 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23785 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_23913 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_24041 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_24169 hlen) (piece_24297 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_0
