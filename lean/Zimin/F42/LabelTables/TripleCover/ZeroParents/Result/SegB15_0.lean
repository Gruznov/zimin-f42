import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB15_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0.Pack03
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0.Pack04

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
open Words Z3Full

theorem piece_9263 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_09263.desc 9263 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_09263.desc) (s := 9263) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_9391 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_09391.desc 9391 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_09391.desc) (s := 9391) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_9519 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_09519.desc 9519 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_09519.desc) (s := 9519) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_9647 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B14_09647.desc 9647 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B14_09647.desc) (s := 9647) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB15_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6703 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6831 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_6959 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7087 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7215 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7343 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7471 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7599 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7727 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7855 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_7983 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_8111 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_8239 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_8367 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_8495 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_8623 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_8751 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_8879 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_9007 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_9135 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_9263 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_9391 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_9519 hlen) (piece_9647 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB15_0
