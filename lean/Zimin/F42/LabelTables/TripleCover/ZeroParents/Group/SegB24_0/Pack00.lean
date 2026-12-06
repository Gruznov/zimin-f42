import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB24_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0
open Words Z3Full

theorem piece_68187 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 LabelDictionary.br3N 68187 32) :=
  checked_zero_piece (d := LabelDictionary.br3N) (s := 68187) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_68219 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_68219.desc 68219 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_68219.desc) (s := 68219) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_68283 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_68283.desc 68283 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_68283.desc) (s := 68283) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_68347 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_68347.desc 68347 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_68347.desc) (s := 68347) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_68411 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_68411.desc 68411 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_68411.desc) (s := 68411) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_68475 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B23_68475.desc 68475 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B23_68475.desc) (s := 68475) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB24_0
