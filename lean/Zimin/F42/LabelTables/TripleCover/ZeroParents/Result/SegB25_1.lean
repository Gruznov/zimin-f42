import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB25_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_1.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_1
open Words Z3Full

theorem piece_73671 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73671.desc 73671 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73671.desc) (s := 73671) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_73703 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73703.desc 73703 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73703.desc) (s := 73703) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_73735 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73735.desc 73735 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73735.desc) (s := 73735) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_73767 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73767.desc 73767 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73767.desc) (s := 73767) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_73799 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73799.desc 73799 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73799.desc) (s := 73799) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_73831 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73831.desc 73831 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73831.desc) (s := 73831) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_73863 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73863.desc 73863 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73863.desc) (s := 73863) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_73895 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_73895.desc 73895 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_73895.desc) (s := 73895) (n := 32) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB25_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73159 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73191 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73223 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73255 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73287 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73319 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73351 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73383 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73415 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73447 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73479 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73511 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73543 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73575 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73607 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73639 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73671 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73703 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73735 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73767 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73799 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73831 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73863 hlen) (piece_73895 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_1
