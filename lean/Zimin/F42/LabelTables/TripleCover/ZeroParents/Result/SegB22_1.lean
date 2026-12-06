import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1
open Words Z3Full

theorem piece_57499 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57499.desc 57499 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57499.desc) (s := 57499) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57563 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57563.desc 57563 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57563.desc) (s := 57563) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57627 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57627.desc 57627 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57627.desc) (s := 57627) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57691 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57691.desc 57691 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57691.desc) (s := 57691) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57755 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57755.desc 57755 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57755.desc) (s := 57755) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57819 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57819.desc 57819 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57819.desc) (s := 57819) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB22_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56347 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56411 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56475 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56539 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56603 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56667 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56731 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56795 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56859 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56923 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_56987 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57051 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57115 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57179 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57243 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57307 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57371 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57435 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57499 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57563 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57627 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57691 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_57755 hlen) (piece_57819 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_1
