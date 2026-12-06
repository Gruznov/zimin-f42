import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_3.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_3.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_3
open Words Z3Full

theorem piece_60443 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60443.desc 60443 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60443.desc) (s := 60443) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_60507 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60507.desc 60507 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60507.desc) (s := 60507) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_60571 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60571.desc 60571 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60571.desc) (s := 60571) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_60635 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60635.desc 60635 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60635.desc) (s := 60635) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_60699 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60699.desc 60699 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60699.desc) (s := 60699) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_60763 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60763.desc 60763 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60763.desc) (s := 60763) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_60827 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60827.desc 60827 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60827.desc) (s := 60827) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_60891 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_60891.desc 60891 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_60891.desc) (s := 60891) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB22_3.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59419 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59483 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59547 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59611 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59675 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59739 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59803 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59867 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59931 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_59995 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60059 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60123 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60187 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60251 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60315 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60379 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60443 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60507 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60571 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60635 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60699 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60763 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60827 hlen) (piece_60891 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_3
