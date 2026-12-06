import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB21_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB21_2
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB21_2.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49363.desc) (s := 49363) (n := 64) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49427.desc) (s := 49427) (n := 64) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49491.desc) (s := 49491) (n := 64) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49555.desc) (s := 49555) (n := 64) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49619.desc) (s := 49619) (n := 64) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49683.desc) (s := 49683) (n := 64) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49747.desc) (s := 49747) (n := 64) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49811.desc) (s := 49811) (n := 64) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49875.desc) (s := 49875) (n := 64) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_49939.desc) (s := 49939) (n := 64) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50003.desc) (s := 50003) (n := 64) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50067.desc) (s := 50067) (n := 64) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50131.desc) (s := 50131) (n := 64) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50195.desc) (s := 50195) (n := 64) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50259.desc) (s := 50259) (n := 64) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50323.desc) (s := 50323) (n := 64) hlen (by decide) (by decide +kernel)
  have p16 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50387.desc) (s := 50387) (n := 64) hlen (by decide) (by decide +kernel)
  have p17 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50451.desc) (s := 50451) (n := 64) hlen (by decide) (by decide +kernel)
  have p18 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50515.desc) (s := 50515) (n := 64) hlen (by decide) (by decide +kernel)
  have p19 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50579.desc) (s := 50579) (n := 64) hlen (by decide) (by decide +kernel)
  have p20 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50643.desc) (s := 50643) (n := 64) hlen (by decide) (by decide +kernel)
  have p21 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50707.desc) (s := 50707) (n := 64) hlen (by decide) (by decide +kernel)
  have p22 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50771.desc) (s := 50771) (n := 64) hlen (by decide) (by decide +kernel)
  have p23 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B20_50835.desc) (s := 50835) (n := 64) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 (all_app (f := gRow rdict) p15 (all_app (f := gRow rdict) p16 (all_app (f := gRow rdict) p17 (all_app (f := gRow rdict) p18 (all_app (f := gRow rdict) p19 (all_app (f := gRow rdict) p20 (all_app (f := gRow rdict) p21 (all_app (f := gRow rdict) p22 p23)))))))))))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB21_2
