import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
open Words Z3Full

theorem piece_16651 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16651.desc 16651 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16651.desc) (s := 16651) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_16779 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16779.desc 16779 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16779.desc) (s := 16779) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_16907 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_16907.desc 16907 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_16907.desc) (s := 16907) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
