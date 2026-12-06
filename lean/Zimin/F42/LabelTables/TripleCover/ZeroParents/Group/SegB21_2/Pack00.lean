import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
open Words Z3Full

theorem piece_49363 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49363.desc 49363 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49363.desc) (s := 49363) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49427 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49427.desc 49427 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49427.desc) (s := 49427) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49491 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49491.desc 49491 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49491.desc) (s := 49491) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49555 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49555.desc 49555 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49555.desc) (s := 49555) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49619 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49619.desc 49619 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49619.desc) (s := 49619) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49683 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49683.desc 49683 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49683.desc) (s := 49683) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
