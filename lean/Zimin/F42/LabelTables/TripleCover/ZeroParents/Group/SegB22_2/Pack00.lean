import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2
open Words Z3Full

theorem piece_57883 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57883.desc 57883 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57883.desc) (s := 57883) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_57947 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_57947.desc 57947 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_57947.desc) (s := 57947) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_58011 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_58011.desc 58011 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_58011.desc) (s := 58011) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_58075 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_58075.desc 58075 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_58075.desc) (s := 58075) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_58139 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_58139.desc 58139 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_58139.desc) (s := 58139) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_58203 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_58203.desc 58203 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_58203.desc) (s := 58203) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_2
