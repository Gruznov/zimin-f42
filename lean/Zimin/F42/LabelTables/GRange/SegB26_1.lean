import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB26_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB26_1
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB26_1.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_75805.desc) (s := 75805) (n := 32) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_75837.desc) (s := 75837) (n := 32) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_75869.desc) (s := 75869) (n := 32) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_75901.desc) (s := 75901) (n := 32) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_75933.desc) (s := 75933) (n := 32) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_75965.desc) (s := 75965) (n := 32) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_75997.desc) (s := 75997) (n := 32) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76029.desc) (s := 76029) (n := 32) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76061.desc) (s := 76061) (n := 32) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76093.desc) (s := 76093) (n := 32) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76125.desc) (s := 76125) (n := 32) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76157.desc) (s := 76157) (n := 32) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76189.desc) (s := 76189) (n := 32) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76221.desc) (s := 76221) (n := 32) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76253.desc) (s := 76253) (n := 32) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76285.desc) (s := 76285) (n := 32) hlen (by decide) (by decide +kernel)
  have p16 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76317.desc) (s := 76317) (n := 32) hlen (by decide) (by decide +kernel)
  have p17 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76349.desc) (s := 76349) (n := 32) hlen (by decide) (by decide +kernel)
  have p18 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76381.desc) (s := 76381) (n := 32) hlen (by decide) (by decide +kernel)
  have p19 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76413.desc) (s := 76413) (n := 32) hlen (by decide) (by decide +kernel)
  have p20 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B25_76445.desc) (s := 76445) (n := 24) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 (all_app (f := gRow rdict) p15 (all_app (f := gRow rdict) p16 (all_app (f := gRow rdict) p17 (all_app (f := gRow rdict) p18 (all_app (f := gRow rdict) p19 p20))))))))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB26_1
