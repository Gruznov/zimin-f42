import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB20_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_2.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_2.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_2
open Words Z3Full

theorem piece_45667 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_45667.desc 45667 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_45667.desc) (s := 45667) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_45795 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_45795.desc 45795 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_45795.desc) (s := 45795) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_45923 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_45923.desc 45923 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_45923.desc) (s := 45923) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_46051 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_46051.desc 46051 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_46051.desc) (s := 46051) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_46179 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_46179.desc 46179 112) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_46179.desc) (s := 46179) (n := 112) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB20_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_43619 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_43747 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_43875 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44003 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44131 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44259 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44387 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44515 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44643 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44771 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_44899 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45027 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45155 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45283 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45411 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45539 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45667 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45795 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_45923 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_46051 hlen) (piece_46179 hlen)))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_2
