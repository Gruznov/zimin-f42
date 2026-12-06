import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_5
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_5.Pack00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_5
open Words Z3Full

theorem piece_54483 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_54483.desc 54483 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_54483.desc) (s := 54483) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_54547 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_54547.desc 54547 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_54547.desc) (s := 54547) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_54611 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_54611.desc 54611 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_54611.desc) (s := 54611) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_54675 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_54675.desc 54675 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_54675.desc) (s := 54675) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_54739 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_54739.desc 54739 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_54739.desc) (s := 54739) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_54803 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_54803.desc 54803 8) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_54803.desc) (s := 54803) (n := 8) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB21_5.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_53971 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54035 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54099 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54163 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54227 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54291 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54355 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54419 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54483 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54547 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54611 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54675 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_54739 hlen) (piece_54803 hlen))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_5
