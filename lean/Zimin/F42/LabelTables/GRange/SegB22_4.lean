import Zimin.F42.LabelTables.GRange.Checks
import Zimin.F42.LabelTables.Tables
import Zimin.F42.LabelDictionary.G.SegB22_4

set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Zimin.F42.LabelTables.GRange.SegB22_4
open Words Z3Full

theorem upper (hlen : AccurateLengths) : LabelDictionary.G.SegB22_4.segEntries.all (gRow rdict) = true := by
  have p00 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_60955.desc) (s := 60955) (n := 64) hlen (by decide) (by decide +kernel)
  have p01 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61019.desc) (s := 61019) (n := 64) hlen (by decide) (by decide +kernel)
  have p02 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61083.desc) (s := 61083) (n := 64) hlen (by decide) (by decide +kernel)
  have p03 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61147.desc) (s := 61147) (n := 64) hlen (by decide) (by decide +kernel)
  have p04 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61211.desc) (s := 61211) (n := 64) hlen (by decide) (by decide +kernel)
  have p05 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61275.desc) (s := 61275) (n := 64) hlen (by decide) (by decide +kernel)
  have p06 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61339.desc) (s := 61339) (n := 64) hlen (by decide) (by decide +kernel)
  have p07 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61403.desc) (s := 61403) (n := 64) hlen (by decide) (by decide +kernel)
  have p08 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61467.desc) (s := 61467) (n := 64) hlen (by decide) (by decide +kernel)
  have p09 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61531.desc) (s := 61531) (n := 64) hlen (by decide) (by decide +kernel)
  have p10 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61595.desc) (s := 61595) (n := 64) hlen (by decide) (by decide +kernel)
  have p11 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61659.desc) (s := 61659) (n := 64) hlen (by decide) (by decide +kernel)
  have p12 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61723.desc) (s := 61723) (n := 64) hlen (by decide) (by decide +kernel)
  have p13 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61787.desc) (s := 61787) (n := 64) hlen (by decide) (by decide +kernel)
  have p14 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61851.desc) (s := 61851) (n := 64) hlen (by decide) (by decide +kernel)
  have p15 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61915.desc) (s := 61915) (n := 64) hlen (by decide) (by decide +kernel)
  have p16 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_61979.desc) (s := 61979) (n := 64) hlen (by decide) (by decide +kernel)
  have p17 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_62043.desc) (s := 62043) (n := 64) hlen (by decide) (by decide +kernel)
  have p18 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_62107.desc) (s := 62107) (n := 64) hlen (by decide) (by decide +kernel)
  have p19 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_62171.desc) (s := 62171) (n := 64) hlen (by decide) (by decide +kernel)
  have p20 := fixed_piece (t := rdict) (d := Z3Tree.Checks.B21_62235.desc) (s := 62235) (n := 40) hlen (by decide) (by decide +kernel)
  exact (all_app (f := gRow rdict) p00 (all_app (f := gRow rdict) p01 (all_app (f := gRow rdict) p02 (all_app (f := gRow rdict) p03 (all_app (f := gRow rdict) p04 (all_app (f := gRow rdict) p05 (all_app (f := gRow rdict) p06 (all_app (f := gRow rdict) p07 (all_app (f := gRow rdict) p08 (all_app (f := gRow rdict) p09 (all_app (f := gRow rdict) p10 (all_app (f := gRow rdict) p11 (all_app (f := gRow rdict) p12 (all_app (f := gRow rdict) p13 (all_app (f := gRow rdict) p14 (all_app (f := gRow rdict) p15 (all_app (f := gRow rdict) p16 (all_app (f := gRow rdict) p17 (all_app (f := gRow rdict) p18 (all_app (f := gRow rdict) p19 p20))))))))))))))))))))
end Zimin.F42.LabelTables.GRange.SegB22_4
