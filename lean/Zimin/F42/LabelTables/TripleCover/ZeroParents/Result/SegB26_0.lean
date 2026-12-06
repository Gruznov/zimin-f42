import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB26_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_0.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_0
open Words Z3Full

theorem piece_75549 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75549.desc 75549 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75549.desc) (s := 75549) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75581 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75581.desc 75581 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75581.desc) (s := 75581) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75613 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75613.desc 75613 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75613.desc) (s := 75613) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75645 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75645.desc 75645 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75645.desc) (s := 75645) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75677 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75677.desc 75677 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75677.desc) (s := 75677) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75709 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75709.desc 75709 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75709.desc) (s := 75709) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75741 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75741.desc 75741 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75741.desc) (s := 75741) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75773 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_75773.desc 75773 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_75773.desc) (s := 75773) (n := 32) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB26_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75037 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75069 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75101 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75133 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75165 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75197 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75229 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75261 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75293 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75325 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75357 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75389 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75421 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75453 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75485 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75517 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75549 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75581 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75613 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75645 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75677 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75709 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75741 hlen) (piece_75773 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_0
