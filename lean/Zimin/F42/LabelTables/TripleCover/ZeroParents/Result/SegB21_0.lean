import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_0.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_0
open Words Z3Full

theorem piece_47443 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_47443.desc 47443 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_47443.desc) (s := 47443) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_47507 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_47507.desc 47507 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_47507.desc) (s := 47507) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_47571 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_47571.desc 47571 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_47571.desc) (s := 47571) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_47635 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_47635.desc 47635 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_47635.desc) (s := 47635) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_47699 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_47699.desc 47699 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_47699.desc) (s := 47699) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_47763 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_47763.desc 47763 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_47763.desc) (s := 47763) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB21_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46291 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46355 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46419 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46483 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46547 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46611 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46675 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46739 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46803 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46867 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46931 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46995 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47059 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47123 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47187 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47251 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47315 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47379 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47443 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47507 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47571 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47635 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47699 hlen) (piece_47763 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_0
