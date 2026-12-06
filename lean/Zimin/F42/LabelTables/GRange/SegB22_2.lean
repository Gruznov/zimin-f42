import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB22_2
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB22_2.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_57883.desc) (s := 57883) (n := 64) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_57947.desc) (s := 57947) (n := 64) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58011.desc) (s := 58011) (n := 64) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58075.desc) (s := 58075) (n := 64) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58139.desc) (s := 58139) (n := 64) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58203.desc) (s := 58203) (n := 64) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58267.desc) (s := 58267) (n := 64) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58331.desc) (s := 58331) (n := 64) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58395.desc) (s := 58395) (n := 64) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58459.desc) (s := 58459) (n := 64) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58523.desc) (s := 58523) (n := 64) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58587.desc) (s := 58587) (n := 64) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58651.desc) (s := 58651) (n := 64) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58715.desc) (s := 58715) (n := 64) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58779.desc) (s := 58779) (n := 64) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58843.desc) (s := 58843) (n := 64) hlen (by decide) (by decide +kernel)
  have p16 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58907.desc) (s := 58907) (n := 64) hlen (by decide) (by decide +kernel)
  have p17 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_58971.desc) (s := 58971) (n := 64) hlen (by decide) (by decide +kernel)
  have p18 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_59035.desc) (s := 59035) (n := 64) hlen (by decide) (by decide +kernel)
  have p19 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_59099.desc) (s := 59099) (n := 64) hlen (by decide) (by decide +kernel)
  have p20 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_59163.desc) (s := 59163) (n := 64) hlen (by decide) (by decide +kernel)
  have p21 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_59227.desc) (s := 59227) (n := 64) hlen (by decide) (by decide +kernel)
  have p22 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_59291.desc) (s := 59291) (n := 64) hlen (by decide) (by decide +kernel)
  have p23 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_59355.desc) (s := 59355) (n := 64) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 (all_app (f := gRow rdict) p15 (all_app (f := gRow rdict) p16 (all_app (f := gRow rdict) p17 (all_app (f := gRow rdict) p18 (all_app (f := gRow rdict) p19 (all_app (f := gRow rdict) p20 (all_app (f := gRow rdict) p21 (all_app (f := gRow rdict) p22 p23)))))))))))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB22_2
