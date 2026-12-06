import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0.Pack03
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0.Pack04
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0.Pack05

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
open Words Z3Full

theorem piece_12567 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12567.desc 12567 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12567.desc) (s := 12567) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_12695 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12695.desc 12695 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12695.desc) (s := 12695) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_12823 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12823.desc 12823 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12823.desc) (s := 12823) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_12951 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_12951.desc 12951 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_12951.desc) (s := 12951) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_13079 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_13079.desc 13079 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_13079.desc) (s := 13079) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_13207 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_13207.desc 13207 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_13207.desc) (s := 13207) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_13335 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_13335.desc 13335 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_13335.desc) (s := 13335) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB16_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_10263 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_10391 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_10519 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_10647 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_10775 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_10903 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11031 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11159 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11287 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11415 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11543 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11671 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11799 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_11927 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12055 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12183 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12311 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12439 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12567 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12695 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12823 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_12951 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_13079 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_13207 hlen) (piece_13335 hlen)))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_0
