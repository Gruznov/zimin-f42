import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB15_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
open Words Z3Full

theorem piece_7855 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07855.desc 7855 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07855.desc) (s := 7855) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_7983 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_07983.desc 7983 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_07983.desc) (s := 7983) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_8111 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_08111.desc 8111 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_08111.desc) (s := 8111) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
