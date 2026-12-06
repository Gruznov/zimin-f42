import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1.Pack03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
open Words Z3Full

theorem piece_34145 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_34145.desc 34145 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_34145.desc) (s := 34145) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_34273 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_34273.desc 34273 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_34273.desc) (s := 34273) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_34401 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_34401.desc 34401 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_34401.desc) (s := 34401) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_34529 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_34529.desc 34529 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_34529.desc) (s := 34529) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_34657 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_34657.desc 34657 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_34657.desc) (s := 34657) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_34785 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_34785.desc 34785 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_34785.desc) (s := 34785) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_34913 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_34913.desc 34913 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_34913.desc) (s := 34913) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB19_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_31969 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32097 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32225 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32353 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32481 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32609 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32737 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32865 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_32993 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_33121 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_33249 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_33377 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_33505 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_33633 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_33761 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_33889 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_34017 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_34145 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_34273 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_34401 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_34529 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_34657 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_34785 hlen) (piece_34913 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_1
