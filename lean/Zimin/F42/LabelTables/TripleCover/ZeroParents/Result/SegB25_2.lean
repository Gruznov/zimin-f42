import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB25_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_2.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_2.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_2
open Words Z3Full

theorem piece_74439 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74439.desc 74439 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74439.desc) (s := 74439) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74471 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74471.desc 74471 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74471.desc) (s := 74471) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74503 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74503.desc 74503 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74503.desc) (s := 74503) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74535 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74535.desc 74535 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74535.desc) (s := 74535) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74567 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74567.desc 74567 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74567.desc) (s := 74567) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74599 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74599.desc 74599 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74599.desc) (s := 74599) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74631 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74631.desc 74631 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74631.desc) (s := 74631) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74663 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74663.desc 74663 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74663.desc) (s := 74663) (n := 32) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB25_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73927 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73959 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_73991 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74023 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74055 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74087 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74119 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74151 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74183 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74215 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74247 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74279 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74311 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74343 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74375 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74407 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74439 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74471 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74503 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74535 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74567 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74599 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74631 hlen) (piece_74663 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_2
