import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB23_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_0.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_0
open Words Z3Full

theorem piece_63427 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63427.desc 63427 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63427.desc) (s := 63427) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_63491 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63491.desc 63491 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63491.desc) (s := 63491) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_63555 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63555.desc 63555 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63555.desc) (s := 63555) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_63619 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63619.desc 63619 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63619.desc) (s := 63619) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_63683 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63683.desc 63683 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63683.desc) (s := 63683) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_63747 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B22_63747.desc 63747 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B22_63747.desc) (s := 63747) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB23_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62275 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62339 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62403 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62467 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62531 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62595 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62659 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62723 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62787 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62851 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62915 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_62979 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63043 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63107 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63171 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63235 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63299 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63363 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63427 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63491 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63555 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63619 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_63683 hlen) (piece_63747 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB23_0
