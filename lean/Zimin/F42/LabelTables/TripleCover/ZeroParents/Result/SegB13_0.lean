import Zimin.F42.LabelTables.TripleCover.ZeroParents.Core
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB13_0
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0.Pack00
import Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0.Pack01

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0
open Words Z3Full

theorem piece_3327 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03327.desc 3327 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03327.desc) (s := 3327) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_3455 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03455.desc 3455 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03455.desc) (s := 3455) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_3583 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03583.desc 3583 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03583.desc) (s := 3583) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_3711 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03711.desc 3711 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03711.desc) (s := 3711) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_3839 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03839.desc 3839 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03839.desc) (s := 3839) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_3967 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_03967.desc 3967 128) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_03967.desc) (s := 3967) (n := 128) hlen (by decide) (by decide +kernel)
theorem piece_4095 (hlen : AccurateLengths) : CoversZero rdict triTree (LabelDictionary.entriesOf wordAt3 Z3Tree.Checks.B12_04095.desc 4095 124) :=
  checked_zero_piece (d := Z3Tree.Checks.B12_04095.desc) (s := 4095) (n := 124) hlen (by decide) (by decide +kernel)
theorem upper (hlen : AccurateLengths) : CoversZero rdict triTree LabelDictionary.G.SegB13_0.segEntries :=
  (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_2559 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_2687 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_2815 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_2943 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3071 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3199 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3327 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3455 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3583 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3711 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3839 hlen) (Zimin.F42.LabelTables.TripleCover.ZeroParents.append (piece_3967 hlen) (piece_4095 hlen)))))))))))))
end Zimin.F42.LabelTables.TripleCover.ZeroParents.Group.SegB13_0
