import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB25_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_3.Pack00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_3
open Words Z3Full

theorem piece_74951 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74951.desc 74951 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74951.desc) (s := 74951) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_74983 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_74983.desc 74983 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_74983.desc) (s := 74983) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_75015 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B24_75015.desc 75015 22) :=
  checked_zero_piece (d := Z3Tree.Checks.B24_75015.desc) (s := 75015) (n := 22) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB25_3.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74695 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74727 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74759 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74791 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74823 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74855 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74887 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74919 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74951 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_74983 hlen) (piece_75015 hlen)))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB25_3
