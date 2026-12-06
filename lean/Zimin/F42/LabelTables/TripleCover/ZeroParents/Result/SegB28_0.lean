import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB28_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB28_0.Pack00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB28_0
open Words Z3Full

theorem piece_77205 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77205.desc 77205 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77205.desc) (s := 77205) (n := 16) hlen (by decide) (by decide +kernel)
theorem piece_77221 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77221.desc 77221 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77221.desc) (s := 77221) (n := 16) hlen (by decide) (by decide +kernel)
theorem piece_77237 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77237.desc 77237 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77237.desc) (s := 77237) (n := 16) hlen (by decide) (by decide +kernel)
theorem piece_77253 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77253.desc 77253 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77253.desc) (s := 77253) (n := 16) hlen (by decide) (by decide +kernel)
theorem piece_77269 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77269.desc 77269 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77269.desc) (s := 77269) (n := 16) hlen (by decide) (by decide +kernel)
theorem piece_77285 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77285.desc 77285 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77285.desc) (s := 77285) (n := 16) hlen (by decide) (by decide +kernel)
theorem piece_77301 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77301.desc 77301 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77301.desc) (s := 77301) (n := 16) hlen (by decide) (by decide +kernel)
theorem piece_77317 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B27_77317.desc 77317 16) :=
  checked_zero_piece (d := Z3Tree.Checks.B27_77317.desc) (s := 77317) (n := 16) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB28_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77109 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77117 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77125 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77133 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77141 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77157 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77173 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77189 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77205 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77221 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77237 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77253 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77269 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77285 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_77301 hlen) (piece_77317 hlen))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB28_0
