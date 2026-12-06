import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB17_2
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB17_2.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_21259.desc) (s := 21259) (n := 94) hlen (by decide) (by decide +kernel)
  exact p00
end Zimin.F42.LabelTables.GRange.SegB17_2
