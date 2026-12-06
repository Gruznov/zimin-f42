import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB20_1
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1.Pack01
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1.Pack02
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1.Pack03

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
open Words Z3Full

theorem piece_42723 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_42723.desc 42723 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_42723.desc) (s := 42723) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_42851 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_42851.desc 42851 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_42851.desc) (s := 42851) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_42979 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_42979.desc 42979 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_42979.desc) (s := 42979) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_43107 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_43107.desc 43107 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_43107.desc) (s := 43107) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_43235 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_43235.desc 43235 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_43235.desc) (s := 43235) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_43363 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_43363.desc 43363 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_43363.desc) (s := 43363) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_43491 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B19_43491.desc 43491 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B19_43491.desc) (s := 43491) (n := 128) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB20_1.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_40547 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_40675 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_40803 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_40931 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41059 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41187 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41315 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41443 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41571 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41699 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41827 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_41955 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42083 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42211 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42339 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42467 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42595 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42723 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42851 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_42979 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_43107 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_43235 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_43363 hlen) (piece_43491 hlen))))))))))))))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB20_1
