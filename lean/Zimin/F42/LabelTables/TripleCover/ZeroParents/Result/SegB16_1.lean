import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB16_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_1.Pack00

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_1
open Words Z3Full

theorem piece_14487 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_14487.desc 14487 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_14487.desc) (s := 14487) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_14615 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_14615.desc 14615 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_14615.desc) (s := 14615) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_14743 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_14743.desc 14743 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_14743.desc) (s := 14743) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_14871 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_14871.desc 14871 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_14871.desc) (s := 14871) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_14999 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B15_14999.desc 14999 116) :=
  checked_zero_piece (d := Z3Tree.Checks.B15_14999.desc) (s := 14999) (n := 116) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB16_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_13463 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_13591 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_13719 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_13847 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_13975 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_14103 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_14231 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_14359 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_14487 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_14615 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_14743 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_14871 hlen) (piece_14999 hlen)))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB16_1
