import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
open Words Z3Full

theorem piece_49747 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49747.desc 49747 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49747.desc) (s := 49747) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49811 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49811.desc 49811 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49811.desc) (s := 49811) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49875 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49875.desc 49875 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49875.desc) (s := 49875) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_49939 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_49939.desc 49939 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_49939.desc) (s := 49939) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50003 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50003.desc 50003 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50003.desc) (s := 50003) (n := 64) hlen (by decide) (by decide +kernel)
theorem piece_50067 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B20_50067.desc 50067 64) :=
  checked_zero_piece (d := Z3Tree.Checks.B20_50067.desc) (s := 50067) (n := 64) hlen (by decide) (by decide +kernel)
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB21_2
