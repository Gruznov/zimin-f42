import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_4
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_4.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_4.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_4
open Words Z3Full

theorem piece_53459 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53459.desc 53459 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53459.desc) (s := 53459) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_53523 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53523.desc 53523 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53523.desc) (s := 53523) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_53587 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53587.desc 53587 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53587.desc) (s := 53587) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_53651 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53651.desc 53651 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53651.desc) (s := 53651) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_53715 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53715.desc 53715 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53715.desc) (s := 53715) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_53779 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53779.desc 53779 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53779.desc) (s := 53779) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_53843 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53843.desc 53843 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53843.desc) (s := 53843) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_53907 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_53907.desc 53907 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_53907.desc) (s := 53907) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB21_4.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52435 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52499 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52563 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52627 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52691 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52755 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52819 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52883 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52947 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53011 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53075 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53139 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53203 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53267 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53331 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53395 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53459 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53523 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53587 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53651 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53715 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53779 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53843 hlen) (piece_53907 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_4
