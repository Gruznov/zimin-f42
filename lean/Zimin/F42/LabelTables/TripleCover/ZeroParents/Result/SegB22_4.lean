import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_4
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_4.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_4.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_4
open Words Z3Full

theorem piece_61979 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_61979.desc 61979 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_61979.desc) (s := 61979) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_62043 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_62043.desc 62043 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_62043.desc) (s := 62043) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_62107 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_62107.desc 62107 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_62107.desc) (s := 62107) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_62171 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_62171.desc 62171 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_62171.desc) (s := 62171) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_62235 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B21_62235.desc 62235 40) :=
  checked_zero_piece (d := Z3Tree.Checks.B21_62235.desc) (s := 62235) (n := 40) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB22_4.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_60955 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61019 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61083 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61147 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61211 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61275 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61339 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61403 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61467 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61531 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61595 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61659 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61723 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61787 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61851 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61915 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_61979 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62043 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62107 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62171 hlen) (piece_62235 hlen)))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB22_4
