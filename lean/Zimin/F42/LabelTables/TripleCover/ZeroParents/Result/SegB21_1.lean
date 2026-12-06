import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1
open Words Z3Full

theorem piece_48979 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_48979.desc 48979 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_48979.desc) (s := 48979) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49043 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49043.desc 49043 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49043.desc) (s := 49043) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49107 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49107.desc 49107 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49107.desc) (s := 49107) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49171 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49171.desc 49171 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49171.desc) (s := 49171) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49235 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49235.desc 49235 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49235.desc) (s := 49235) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49299 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49299.desc 49299 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49299.desc) (s := 49299) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB21_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47827 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47891 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_47955 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48019 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48083 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48147 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48211 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48275 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48339 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48403 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48467 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48531 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48595 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48659 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48723 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48787 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48851 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48915 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_48979 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49043 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49107 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49171 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_49235 hlen) (piece_49299 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_1
