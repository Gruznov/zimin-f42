import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_3
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_3.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_3.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_3
open Words Z3Full

theorem piece_51923 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_51923.desc 51923 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_51923.desc) (s := 51923) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_51987 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_51987.desc 51987 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_51987.desc) (s := 51987) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_52051 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_52051.desc 52051 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_52051.desc) (s := 52051) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_52115 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_52115.desc 52115 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_52115.desc) (s := 52115) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_52179 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_52179.desc 52179 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_52179.desc) (s := 52179) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_52243 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_52243.desc 52243 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_52243.desc) (s := 52243) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_52307 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_52307.desc 52307 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_52307.desc) (s := 52307) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_52371 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_52371.desc 52371 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_52371.desc) (s := 52371) (n := 64) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB21_3.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50899 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_50963 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51027 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51091 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51155 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51219 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51283 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51347 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51411 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51475 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51539 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51603 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51667 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51731 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51795 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51859 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51923 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_51987 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52051 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52115 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52179 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52243 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_52307 hlen) (piece_52371 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_3
