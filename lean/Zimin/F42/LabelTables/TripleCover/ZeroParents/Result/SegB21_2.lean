import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
open Words Z3Full

theorem piece_50515 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50515.desc 50515 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50515.desc) (s := 50515) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50579 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50579.desc 50579 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50579.desc) (s := 50579) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50643 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50643.desc 50643 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50643.desc) (s := 50643) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50707 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50707.desc 50707 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50707.desc) (s := 50707) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50771 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50771.desc 50771 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50771.desc) (s := 50771) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50835 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50835.desc 50835 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50835.desc) (s := 50835) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB21_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49363 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49427 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49491 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49555 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49619 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49683 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49747 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49811 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49875 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49939 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50003 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50067 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50131 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50195 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50259 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50323 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50387 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50451 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50515 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50579 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50643 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50707 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50771 hlen) (piece_50835 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
