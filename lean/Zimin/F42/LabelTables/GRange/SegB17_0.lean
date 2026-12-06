import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB17_0

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB17_0
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB17_0.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_15115.desc) (s := 15115) (n := 128) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_15243.desc) (s := 15243) (n := 128) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_15371.desc) (s := 15371) (n := 128) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_15499.desc) (s := 15499) (n := 128) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_15627.desc) (s := 15627) (n := 128) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_15755.desc) (s := 15755) (n := 128) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_15883.desc) (s := 15883) (n := 128) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16011.desc) (s := 16011) (n := 128) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16139.desc) (s := 16139) (n := 128) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16267.desc) (s := 16267) (n := 128) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16395.desc) (s := 16395) (n := 128) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16523.desc) (s := 16523) (n := 128) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16651.desc) (s := 16651) (n := 128) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16779.desc) (s := 16779) (n := 128) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_16907.desc) (s := 16907) (n := 128) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17035.desc) (s := 17035) (n := 128) hlen (by decide) (by decide +kernel)
  have p16 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17163.desc) (s := 17163) (n := 128) hlen (by decide) (by decide +kernel)
  have p17 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17291.desc) (s := 17291) (n := 128) hlen (by decide) (by decide +kernel)
  have p18 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17419.desc) (s := 17419) (n := 128) hlen (by decide) (by decide +kernel)
  have p19 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17547.desc) (s := 17547) (n := 128) hlen (by decide) (by decide +kernel)
  have p20 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17675.desc) (s := 17675) (n := 128) hlen (by decide) (by decide +kernel)
  have p21 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17803.desc) (s := 17803) (n := 128) hlen (by decide) (by decide +kernel)
  have p22 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_17931.desc) (s := 17931) (n := 128) hlen (by decide) (by decide +kernel)
  have p23 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B16_18059.desc) (s := 18059) (n := 128) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 (all_app (f := gRow rdict) p15 (all_app (f := gRow rdict) p16 (all_app (f := gRow rdict) p17 (all_app (f := gRow rdict) p18 (all_app (f := gRow rdict) p19 (all_app (f := gRow rdict) p20 (all_app (f := gRow rdict) p21 (all_app (f := gRow rdict) p22 p23)))))))))))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB17_0
