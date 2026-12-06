import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
open Words Z3Full

theorem piece_50131 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50131.desc 50131 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50131.desc) (s := 50131) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50195 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50195.desc 50195 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50195.desc) (s := 50195) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50259 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50259.desc 50259 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50259.desc) (s := 50259) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50323 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50323.desc 50323 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50323.desc) (s := 50323) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50387 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50387.desc 50387 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50387.desc) (s := 50387) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50451 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50451.desc 50451 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50451.desc) (s := 50451) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
