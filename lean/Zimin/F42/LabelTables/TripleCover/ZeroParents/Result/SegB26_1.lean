import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB26_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_1.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_1
open Words Z3Full

theorem piece_76317 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_76317.desc 76317 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_76317.desc) (s := 76317) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_76349 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_76349.desc 76349 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_76349.desc) (s := 76349) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_76381 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_76381.desc 76381 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_76381.desc) (s := 76381) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_76413 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_76413.desc 76413 32) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_76413.desc) (s := 76413) (n := 32) hlen (by decide) (by decide +kernel)
theorem piece_76445 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B25_76445.desc 76445 24) :=
  checked_zero_piece (d := Z3Tree.Checks.B25_76445.desc) (s := 76445) (n := 24) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB26_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75805 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75837 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75869 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75901 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75933 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75965 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_75997 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76029 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76061 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76093 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76125 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76157 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76189 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76221 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76253 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76285 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76317 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76349 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76381 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_76413 hlen) (piece_76445 hlen)))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB26_1
