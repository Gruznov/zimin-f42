import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.Pack03
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.Pack04
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.Pack05
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0.Pack06

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
open Words Z3Full

theorem piece_17803 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_17803.desc 17803 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_17803.desc) (s := 17803) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_17931 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_17931.desc 17931 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_17931.desc) (s := 17931) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_18059 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B16_18059.desc 18059 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B16_18059.desc) (s := 18059) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB17_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_15115 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_15243 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_15371 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_15499 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_15627 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_15755 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_15883 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16011 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16139 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16267 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16395 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16523 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16651 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16779 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_16907 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17035 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17163 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17291 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17419 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17547 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17675 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17803 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_17931 hlen) (piece_18059 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB17_0
