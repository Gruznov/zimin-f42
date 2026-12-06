import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1
open Words Z3Full

theorem piece_48211 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_48211.desc 48211 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_48211.desc) (s := 48211) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_48275 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_48275.desc 48275 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_48275.desc) (s := 48275) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_48339 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_48339.desc 48339 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_48339.desc) (s := 48339) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_48403 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_48403.desc 48403 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_48403.desc) (s := 48403) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_48467 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_48467.desc 48467 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_48467.desc) (s := 48467) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_48531 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_48531.desc 48531 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_48531.desc) (s := 48531) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1
