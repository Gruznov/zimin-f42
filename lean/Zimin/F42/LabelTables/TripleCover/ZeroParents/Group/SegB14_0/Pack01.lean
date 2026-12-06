import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB14_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
open Words Z3Full

theorem piece_4603 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_04603.desc 4603 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_04603.desc) (s := 4603) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_4731 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_04731.desc 4731 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_04731.desc) (s := 4731) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_4859 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B13_04859.desc 4859 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B13_04859.desc) (s := 4859) (n := 128) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB14_0
