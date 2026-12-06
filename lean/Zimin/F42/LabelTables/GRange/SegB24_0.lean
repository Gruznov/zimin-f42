import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB24_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB24_0
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB24_0.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := LabelDictionary.br3N) (s := 68187) (n := 32) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68219.desc) (s := 68219) (n := 64) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68283.desc) (s := 68283) (n := 64) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68347.desc) (s := 68347) (n := 64) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68411.desc) (s := 68411) (n := 64) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68475.desc) (s := 68475) (n := 64) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68539.desc) (s := 68539) (n := 64) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68603.desc) (s := 68603) (n := 64) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68667.desc) (s := 68667) (n := 64) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68731.desc) (s := 68731) (n := 64) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68795.desc) (s := 68795) (n := 64) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68859.desc) (s := 68859) (n := 64) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68923.desc) (s := 68923) (n := 64) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_68987.desc) (s := 68987) (n := 64) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69051.desc) (s := 69051) (n := 64) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69115.desc) (s := 69115) (n := 64) hlen (by decide) (by decide +kernel)
  have p16 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69179.desc) (s := 69179) (n := 64) hlen (by decide) (by decide +kernel)
  have p17 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69243.desc) (s := 69243) (n := 64) hlen (by decide) (by decide +kernel)
  have p18 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69307.desc) (s := 69307) (n := 64) hlen (by decide) (by decide +kernel)
  have p19 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69371.desc) (s := 69371) (n := 64) hlen (by decide) (by decide +kernel)
  have p20 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69435.desc) (s := 69435) (n := 64) hlen (by decide) (by decide +kernel)
  have p21 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69499.desc) (s := 69499) (n := 64) hlen (by decide) (by decide +kernel)
  have p22 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69563.desc) (s := 69563) (n := 64) hlen (by decide) (by decide +kernel)
  have p23 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69627.desc) (s := 69627) (n := 64) hlen (by decide) (by decide +kernel)
  have p24 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B23_69691.desc) (s := 69691) (n := 64) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 (all_app (f := gRow rdict) p15 (all_app (f := gRow rdict) p16 (all_app (f := gRow rdict) p17 (all_app (f := gRow rdict) p18 (all_app (f := gRow rdict) p19 (all_app (f := gRow rdict) p20 (all_app (f := gRow rdict) p21 (all_app (f := gRow rdict) p22 (all_app (f := gRow rdict) p23 p24))))))))))))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB24_0
