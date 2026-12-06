import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB20_1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB20_1
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB20_1.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_40547.desc) (s := 40547) (n := 128) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_40675.desc) (s := 40675) (n := 128) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_40803.desc) (s := 40803) (n := 128) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_40931.desc) (s := 40931) (n := 128) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41059.desc) (s := 41059) (n := 128) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41187.desc) (s := 41187) (n := 128) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41315.desc) (s := 41315) (n := 128) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41443.desc) (s := 41443) (n := 128) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41571.desc) (s := 41571) (n := 128) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41699.desc) (s := 41699) (n := 128) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41827.desc) (s := 41827) (n := 128) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_41955.desc) (s := 41955) (n := 128) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42083.desc) (s := 42083) (n := 128) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42211.desc) (s := 42211) (n := 128) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42339.desc) (s := 42339) (n := 128) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42467.desc) (s := 42467) (n := 128) hlen (by decide) (by decide +kernel)
  have p16 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42595.desc) (s := 42595) (n := 128) hlen (by decide) (by decide +kernel)
  have p17 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42723.desc) (s := 42723) (n := 128) hlen (by decide) (by decide +kernel)
  have p18 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42851.desc) (s := 42851) (n := 128) hlen (by decide) (by decide +kernel)
  have p19 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_42979.desc) (s := 42979) (n := 128) hlen (by decide) (by decide +kernel)
  have p20 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_43107.desc) (s := 43107) (n := 128) hlen (by decide) (by decide +kernel)
  have p21 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_43235.desc) (s := 43235) (n := 128) hlen (by decide) (by decide +kernel)
  have p22 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_43363.desc) (s := 43363) (n := 128) hlen (by decide) (by decide +kernel)
  have p23 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B19_43491.desc) (s := 43491) (n := 128) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 (all_app (f := gRow rdict) p15 (all_app (f := gRow rdict) p16 (all_app (f := gRow rdict) p17 (all_app (f := gRow rdict) p18 (all_app (f := gRow rdict) p19 (all_app (f := gRow rdict) p20 (all_app (f := gRow rdict) p21 (all_app (f := gRow rdict) p22 p23)))))))))))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB20_1
