import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB18_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1.Pack02

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1
open Words Z3Full

theorem piece_26857 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_26857.desc 26857 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_26857.desc) (s := 26857) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_26985 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_26985.desc 26985 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_26985.desc) (s := 26985) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_27113 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_27113.desc 27113 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_27113.desc) (s := 27113) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_27241 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_27241.desc 27241 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_27241.desc) (s := 27241) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_27369 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B17_27369.desc 27369 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B17_27369.desc) (s := 27369) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB18_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_24425 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_24553 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_24681 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_24809 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_24937 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25065 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25193 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25321 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25449 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25577 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25705 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25833 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_25961 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26089 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26217 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26345 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26473 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26601 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26729 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26857 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_26985 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_27113 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_27241 hlen) (piece_27369 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB18_1
