import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB19_2
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_2.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_2.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_2
open Words Z3Full

theorem piece_37089 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_37089.desc 37089 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_37089.desc) (s := 37089) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_37217 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_37217.desc 37217 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_37217.desc) (s := 37217) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_37345 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B18_37345.desc 37345 66) :=
  checked_zero_piece (d := Z3Tree.Checks.B18_37345.desc) (s := 37345) (n := 66) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB19_2.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35041 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35169 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35297 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35425 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35553 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35681 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35809 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_35937 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36065 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36193 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36321 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36449 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36577 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36705 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36833 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_36961 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_37089 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_37217 hlen) (piece_37345 hlen)))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB19_2
