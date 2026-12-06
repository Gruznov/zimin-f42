import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.Term

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.Term
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.Term.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77333) (n := 16) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77349) (n := 8) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77357) (n := 8) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77365) (n := 8) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77373) (n := 8) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 p04))))
end Zimin.F42.LabelTables.GRange.Term
