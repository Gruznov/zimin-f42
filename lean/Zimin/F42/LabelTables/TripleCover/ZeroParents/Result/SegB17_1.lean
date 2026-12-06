import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_1.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_1
open Words Z3Full

theorem piece_20235 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_20235.desc 20235 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_20235.desc) (s := 20235) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_20363 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_20363.desc 20363 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_20363.desc) (s := 20363) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_20491 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_20491.desc 20491 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_20491.desc) (s := 20491) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_20619 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_20619.desc 20619 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_20619.desc) (s := 20619) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_20747 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_20747.desc 20747 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_20747.desc) (s := 20747) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_20875 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_20875.desc 20875 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_20875.desc) (s := 20875) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_21003 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_21003.desc 21003 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_21003.desc) (s := 21003) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_21131 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_21131.desc 21131 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_21131.desc) (s := 21131) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB17_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_18187 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_18315 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_18443 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_18571 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_18699 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_18827 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_18955 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19083 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19211 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19339 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19467 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19595 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19723 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19851 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_19979 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_20107 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_20235 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_20363 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_20491 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_20619 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_20747 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_20875 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_21003 hlen) (piece_21131 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_1
