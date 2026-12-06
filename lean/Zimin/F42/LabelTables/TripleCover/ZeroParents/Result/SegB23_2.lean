import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB23_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_2.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_2.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_2
open Words Z3Full

theorem piece_66371 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66371.desc 66371 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66371.desc) (s := 66371) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_66435 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66435.desc 66435 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66435.desc) (s := 66435) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_66499 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66499.desc 66499 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66499.desc) (s := 66499) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_66563 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66563.desc 66563 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66563.desc) (s := 66563) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_66627 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66627.desc 66627 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66627.desc) (s := 66627) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_66691 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66691.desc 66691 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66691.desc) (s := 66691) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_66755 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66755.desc 66755 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66755.desc) (s := 66755) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_66819 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_66819.desc 66819 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_66819.desc) (s := 66819) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB23_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65347 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65411 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65475 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65539 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65603 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65667 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65731 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65795 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65859 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65923 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_65987 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66051 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66115 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66179 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66243 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66307 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66371 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66435 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66499 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66563 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66627 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66691 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_66755 hlen) (piece_66819 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_2
