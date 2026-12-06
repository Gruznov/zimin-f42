import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB20_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
open Words Z3Full

theorem piece_41315 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_41315.desc 41315 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_41315.desc) (s := 41315) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_41443 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_41443.desc 41443 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_41443.desc) (s := 41443) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_41571 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_41571.desc 41571 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_41571.desc) (s := 41571) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
