import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB28_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB28_0
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB28_0.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77109) (n := 8) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77117) (n := 8) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77125) (n := 8) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 77133) (n := 8) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77141.desc) (s := 77141) (n := 16) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77157.desc) (s := 77157) (n := 16) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77173.desc) (s := 77173) (n := 16) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77189.desc) (s := 77189) (n := 16) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77205.desc) (s := 77205) (n := 16) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77221.desc) (s := 77221) (n := 16) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77237.desc) (s := 77237) (n := 16) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77253.desc) (s := 77253) (n := 16) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77269.desc) (s := 77269) (n := 16) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77285.desc) (s := 77285) (n := 16) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77301.desc) (s := 77301) (n := 16) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B27_77317.desc) (s := 77317) (n := 16) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 p15)))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB28_0
